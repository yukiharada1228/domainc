import DomainC.IR.Value
import DomainC.Model.MachineData
/-!
# Test fixture generation (D13)

Fixtures check generated code against the Lean reference semantics; they do
not validate business requirements (those need hand-written acceptance
tests, plan §13). Bigints are decimal strings (`{"$nat": "…"}`), as in
`DomainC.IR.Value`.

* Machines: every row of the kernel-extracted table, with its events.
* IR definitions: boundary samples per type (0, 1, 2^53 + 1, negatives,
  every constructor, …), combined and capped; the expected result is
  computed by the Lean IR evaluator (`Expr.eval`).
-/
namespace DomainC.TestGen
open Lean DomainC.IR

def natSamples : List Nat := [0, 1, 2, 9007199254740991, 9007199254740992, 9007199254740993]
def intSamples : List Int :=
  [-9007199254740993, -9007199254740992, -1, 0, 1, 2, 9007199254740992, 9007199254740993]

/-- At most `cap` elements spread evenly over `xs` (keeps variety in every
position instead of truncating a prefix). -/
def spread {α : Type} (cap : Nat) (xs : List α) : List α :=
  if xs.length ≤ cap || cap == 0 then xs else
    let stride := (xs.length + cap - 1) / cap
    (List.range cap).filterMap fun i => xs[i * stride]?

/-- Interleave two lists (`a₁ b₁ a₂ b₂ …`), so neither side is dropped by a cap. -/
def interleave {α : Type} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: interleave xs ys

/-- The Cartesian product ordered by diagonals: `(xᵢ, y₍ᵢ₊ₖ₎ mod m)` for
k = 0, 1, … (#129). Same pairs as the lexicographic product, but evenly
spaced picks from it vary the relation between the components (e.g. both
`start < stop` and `start > stop`) instead of only the first one. -/
def diagonals {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  let m := ys.length
  (List.range m).flatMap fun k =>
    (xs.zipIdx).filterMap fun (x, i) => (ys[(i + k) % m]?).map (x, ·)

/-- Cartesian combination, sampled down to `cap` elements. The j-th pick
takes column `j mod n` of diagonal `⌊j·m / cap⌋` (#138): every value of the
first component recurs, and the diagonals (the relation between the
components, #129) are spread over the whole product. Picking evenly spaced
elements of the diagonal order instead would fix the first component when
the stride equals `n`. -/
def pairs {α β : Type} (cap : Nat) (xs : List α) (ys : List β) : List (α × β) :=
  let n := xs.length
  let m := ys.length
  if n * m ≤ cap || cap == 0 then diagonals xs ys else
    (List.range cap).filterMap fun j =>
      let k := j * m / cap
      let i := j % n
      match xs[i]?, ys[(i + k) % m]? with
      | some x, some y => some (x, y)
      | _, _ => none

/-- A deterministic 64-bit mix (the splitmix64 finaliser). -/
def mix64 (x : UInt64) : UInt64 :=
  let z := x + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- `cap` tuples from per-component samples `comps` (#140). Component 0
cycles through all its values; every other component's index is a
deterministic hash of the pick number and the component position, so any
two components vary nearly independently (nested pairwise sampling tied the
inner fields to the outer ones). Small products are used whole. -/
def tuples (cap : Nat) (comps : List (List Json)) : List (List Json) :=
  let total := comps.foldl (fun acc c => acc * c.length) 1
  if comps.any (·.isEmpty) then [] else
  if total ≤ cap || cap == 0 then
    comps.foldr (fun c acc => c.flatMap fun x => acc.map (x :: ·)) [[]]
  else
    (List.range cap).map fun j =>
      (comps.zipIdx).map fun (c, i) =>
        let k := if i == 0 then j % c.length
          else (mix64 (UInt64.ofNat (j * 1000003 + i * 7919))).toNat % c.length
        c[k]!

/-- The components of a right-nested product `a × (b × …)`. -/
def prodComponents : Ty → List Ty
  | .prod a b => a :: prodComponents b
  | t => [t]

/-- Drop repeated samples, keeping the first occurrence. -/
def dedupJson (xs : List Json) : List Json :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- A tuple as the right-nested JSON pair it denotes. -/
def nestJson : List Json → Json
  | [] => Json.null
  | [x] => x
  | x :: rest => Json.arr #[x, nestJson rest]

/-- Take one element from each list in turn (`a₁ b₁ c₁ a₂ b₂ c₂ …`). -/
partial def roundRobin {α : Type} (xss : List (List α)) : List α :=
  let xss := xss.filter (!·.isEmpty)
  if xss.isEmpty then [] else xss.filterMap (·.head?) ++ roundRobin (xss.map (·.drop 1))

/-- The alternatives of a right-nested sum, each with its JSON injection. -/
def alternatives : Ty → List ((Json → Json) × Ty)
  | .sum a b =>
    ((fun x => Json.mkObj [("_tag", "Inl"), ("value", x)]), a) ::
      (alternatives b).map fun (w, t) => ((fun y => Json.mkObj [("_tag", "Inr"), ("value", w y)]), t)
  | t => [(id, t)]

/-- Boundary samples of a type as JSON values (`cap` bounds the size). -/
partial def samples (cap : Nat) : Ty → List Json
  | .bool => [Json.bool false, Json.bool true]
  | .unit => [Json.null]
  | .nat => natSamples.map fun n => Json.mkObj [("$nat", toString n)]
  | .int => intSamples.map fun i => Json.mkObj [("$int", toString i)]
  | .enum _ cs => cs.map Json.str
  | t@(.prod a b) =>
    -- #140: nested pairwise picks keep correlated combinations (e.g. a
    -- command naming the same key as the state); independent tuples vary
    -- every pair of fields. Both, interleaved, deduplicated, capped.
    let nested := (pairs cap (samples cap a) (samples cap b)).map fun (x, y) => Json.arr #[x, y]
    let indep := (tuples cap ((prodComponents t).map (samples cap))).map nestJson
    (dedupJson (interleave nested indep)).take cap
  | t@(.sum _ _) =>
    -- #148: a right-nested sum (e.g. a variant's constructors) is one choice
    -- among all its alternatives: take them in turn, so the k-th alternative
    -- is not left with 1/2^(k+1) of the samples
    (roundRobin ((alternatives t).map fun (wrap, a) => (samples cap a).map wrap)).take cap
  | .option a => (Json.mkObj [("_tag", "None")] :: (samples cap a).map fun x => Json.mkObj [("_tag", "Some"), ("value", x)]).take cap
  | .result e a =>
    (interleave ((samples cap a).map fun x => Json.mkObj [("_tag", "Ok"), ("value", x)])
      ((samples cap e).map fun x => Json.mkObj [("_tag", "Error"), ("error", x)])).take cap
  | .list a =>
    let xs := samples cap a
    ([Json.arr #[]] ++ (xs.map fun x => Json.arr #[x]) ++
      (pairs cap xs xs |>.map fun (x, y) => Json.arr #[x, y])).take cap
  | ty@(.named _ fs t) =>
    if ty.isVariant then samples cap t  -- #82: a variant is its nested sum
    else
    -- right-nested product samples, re-keyed by field name
    (samples cap t).filterMap fun j => toRecord fs j
where
  toRecord (fs : List String) (j : Json) : Option Json := do
    let vals ← flatten fs.length j
    return Json.mkObj (fs.zip vals)
  flatten : Nat → Json → Option (List Json)
    | 0, _ => some []
    | 1, j => some [j]
    | n + 2, j => do
      let arr ← j.getArr?.toOption
      if arr.size != 2 then none
      return arr[0]! :: (← flatten (n + 1) arr[1]!)

def tsName (id : String) : String := id.map fun c => if c == '.' then '_' else c

/-- Index of the alternative a sum value takes (`Inr` nesting depth). -/
partial def altIndex (nAlt : Nat) (v : Json) (i : Nat := 0) : Nat :=
  if i + 1 ≥ nAlt then i else
  match v.getObjValAs? String "_tag", v.getObjVal? "value" with
  | .ok "Inr", .ok w => altIndex nAlt w (i + 1)
  | _, _ => i

/-- A decider among the exported definitions, recognised by its types:
`decide : (S × C) → Result E (List Ev)`, `evolve : (S × Ev) → S`, and
optionally `initial : Unit → S`. -/
def findDecider (defs : List Def) : Option (Def × Def × Option Def) := do
  let ex := defs.filter (·.export_)
  let dec ← ex.find? fun d => match d.param, d.result with
    | .prod s _, .result _ (.list ev) => ex.any fun e => e.param == .prod s ev && e.result == s
    | _, _ => false
  let .prod sTy _ := dec.param | none
  let .result _ (.list evTy) := dec.result | none
  let evo ← ex.find? fun e => e.param == .prod sTy evTy && e.result == sTy
  let ini := ex.find? fun i => i.param == .unit && i.result == sTy
  return (dec, evo, ini)

/-- #148: `decide` arguments on states reached from `initial` and the sampled
states by accepted commands (bounded breadth-first), paired with the sampled
commands. Boundary samples alone rarely give a state where a later command
(approve, finalize, …) succeeds. These are extra differential cases; their
expected results come from the same evaluator, and nothing is claimed about
reachability. -/
def reachedDecideArgs (dec evo : Def) (ini : Option Def) (cap : Nat := 64) (depth : Nat := 3)
    (maxStates : Nat := 128) : Except String (List Json) := do
  let .prod sTy cTy := dec.param | return []
  let cmds := samples cap cTy
  let starts := (← match ini with
    | some i => do pure [← i.evalJson Json.null]
    | none => pure []) ++ (samples cap sTy)
  let mut seen : List Json := starts
  let mut reached : List Json := []
  let mut frontier := starts
  for _ in [0:depth] do
    let mut next : List Json := []
    for s in frontier do
      for c in cmds do
        let r ← dec.evalJson (Json.arr #[s, c])
        if let .ok "Ok" := r.getObjValAs? String "_tag" then
          let evs ← r.getObjValAs? (Array Json) "value"
          let mut st := s
          for ev in evs do st ← evo.evalJson (Json.arr #[st, ev])
          if seen.length < maxStates && !seen.contains st then
            seen := seen ++ [st]
            reached := reached ++ [st]
            next := next ++ [st]
    frontier := next
  -- every reached state against every command; keep a bounded number per
  -- (command alternative, Ok/Error), so each command kind gets accepted and
  -- rejected cases whenever the exploration produced any
  let nAlt := (alternatives (match cTy with | .named _ _ t => t | t => t)).length
  let per := max 1 (cap / (2 * nAlt))
  let mut kept : List (Nat × Bool × Json) := []
  for st in reached do
    for c in cmds do
      let k := altIndex nAlt c
      let ok := match (← dec.evalJson (Json.arr #[st, c])).getObjValAs? String "_tag" with
        | .ok "Ok" => true
        | _ => false
      if (kept.filter fun (k', ok', _) => k' == k && ok' == ok).length < per then
        kept := kept ++ [(k, ok, Json.arr #[st, c])]
  return kept.map (·.2.2)

/-- Fixtures for exported IR definitions. A sample the Lean evaluator cannot
decode/evaluate is an error (never silently dropped). -/
def irFixtures (defs : List Def) (capPerDef : Nat := 64) : Except String Json := do
  let mut cases : Array Json := #[]
  let extra : List (String × List Json) ← match findDecider defs with
    | some (dec, evo, ini) => do pure [(dec.id, ← reachedDecideArgs dec evo ini capPerDef)]
    | none => pure []
  for d in defs.filter (·.export_) do
    let ss := (samples capPerDef d.param).take capPerDef
    if ss.isEmpty then throw s!"no samples for {d.id}"
    let more := ((extra.find? (·.1 == d.id)).map (·.2)).getD []
    for arg in ss ++ more.filter (!ss.contains ·) do
      match d.evalJson arg with
      | .ok v => cases := cases.push (Json.mkObj [("fn", tsName d.id), ("decl", d.id), ("arg", arg), ("expected", v)])
      | .error m => throw s!"cannot evaluate {d.id} on generated sample {arg.compress}: {m}"
  return Json.mkObj [("kind", "ir"), ("cases", Json.arr cases)]

/-- Fixtures for a finite machine: every table row with its events. -/
def machineFixtures (d : MachineData) : Except String Json := do
  let evs ← if d.rowEvents.length == d.rows.length then pure d.rowEvents
    else if d.rowEvents.isEmpty then pure (d.rows.map fun _ => [])
    else throw "event table length does not match the transition table"
  let cases := (d.rows.zip evs).map fun ((s, c, ok, t), es) =>
    Json.mkObj [("state", s), ("command", c),
      ("expected", if ok then Json.mkObj [("ok", t)] else Json.mkObj [("error", t)]),
      ("events", Json.arr (es.toArray.map Json.str))]
  return Json.mkObj [("kind", "machine"), ("stateType", d.stateName), ("commandType", d.commandName),
    ("hasEvents", !d.events.isEmpty), ("cases", Json.arr cases.toArray)]

end DomainC.TestGen
