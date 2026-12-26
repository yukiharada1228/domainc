import DomainC.IR.Json
import DomainC.Frontend.Lower
import DomainC.Verification.Elab
import DomainC.Verification.Audit
-- The generated validation source imports these; importing them here puts
-- their .olean files in the worker's build closure (#80).
import DomainC.Verified.ToIR
import DomainC.Verified.Compile
/-!
# Translation validation of lowering (D17, `ir_verified`)

The frontend's lowering is not proved correct in general. Instead, for every
lowered definition we generate — and have the Lean kernel check — the theorem

  `∀ x₁ … xₙ, irᵢ.eval (.cons (ToIR.conv (x₁, …, xₙ)) .nil) = ToIR.conv (f x₁ … xₙ)`

where `irᵢ` is the lowered IR as a typed term and `ToIR.conv` the
representation of Lean values as IR values (instances for the entry's enums
and structures are generated alongside). The proof is one generic tactic; if
it fails for any definition, `ir` stays `not_verified` (nothing is assumed).
-/
namespace DomainC.Verified
open Lean DomainC.IR

def lq (s : String) : String := "\"" ++ s ++ "\""

/-- A list of string literals without list-literal notation (`[a, b]` is a
syntax extension that is unavailable when the worker re-elaborates after
importing modules in-process). -/
def lstr (xs : List String) : String :=
  xs.foldr (fun x acc => s!"(List.cons {lq x} {acc})") "List.nil"

partial def tySrc : Ty → String
  | .bool => ".bool" | .unit => ".unit" | .nat => ".nat" | .int => ".int"
  | .enum n cs => s!"(.enum {lq n} {lstr cs})"
  | .prod a b => s!"(.prod {tySrc a} {tySrc b})"
  | .sum a b => s!"(.sum {tySrc a} {tySrc b})"
  | .option a => s!"(.option {tySrc a})"
  | .result e a => s!"(.result {tySrc e} {tySrc a})"
  | .named n fs t => s!"(.named {lq n} {lstr fs} {tySrc t})"
  | .list a => s!"(.list {tySrc a})"

def varSrc {Γ : Ctx} {τ : Ty} : Var Γ τ → String
  | .here => ".here"
  | .there x => s!"(.there {varSrc x})"

def binSrc {a b c : Ty} (o : BinOp a b c) : String := "." ++ (reprStr o).drop ("DomainC.IR.BinOp.".length)
def unSrc {a b : Ty} (o : UnOp a b) : String := "." ++ (reprStr o).drop ("DomainC.IR.UnOp.".length)

/-- Typed IR expression as Lean source (elaborated against its type). The
types inside the expression are written by `tyS` (#230: a long type is
written as the name of an `abbrev` declared once, see `bodyTypeAbbrevs`). -/
partial def exprSrcWith (tyS : Ty → String) (calls : List (String × Nat)) {Γ : Ctx} {τ : Ty} : Expr Γ τ → String
  | .var x => s!"(.var {varSrc x})"
  | .litBool b => s!"(.litBool {b})"
  | .litNat n => s!"(.litNat {n})"
  | .litInt i => s!"(.litInt ({i}))"
  | .unit => ".unit"
  | .enumLit i => s!"(.enumLit ⟨{i.val}, by decide⟩)"
  | .enumEq a b => s!"(.enumEq {exprSrcWith tyS calls a} {exprSrcWith tyS calls b})"
  | .let_ e b => s!"(.let_ {exprSrcWith tyS calls e} {exprSrcWith tyS calls b})"
  | .ite c t f => s!"(.ite {exprSrcWith tyS calls c} {exprSrcWith tyS calls t} {exprSrcWith tyS calls f})"
  | .bin o a b => s!"(.bin {binSrc o} {exprSrcWith tyS calls a} {exprSrcWith tyS calls b})"
  | .un o a => s!"(.un {unSrc o} {exprSrcWith tyS calls a})"
  | .pair a b => s!"(.pair {exprSrcWith tyS calls a} {exprSrcWith tyS calls b})"
  | .fst p => s!"(.fst {exprSrcWith tyS calls p})"
  | .snd p => s!"(.snd {exprSrcWith tyS calls p})"
  | .inl b x => s!"(.inl {tyS b} {exprSrcWith tyS calls x})"
  | .inr a x => s!"(.inr {tyS a} {exprSrcWith tyS calls x})"
  | .caseSum s l r => s!"(.caseSum {exprSrcWith tyS calls s} {exprSrcWith tyS calls l} {exprSrcWith tyS calls r})"
  | .none a => s!"(.none {tyS a})"
  | .some x => s!"(.some {exprSrcWith tyS calls x})"
  | .caseOption o n s => s!"(.caseOption {exprSrcWith tyS calls o} {exprSrcWith tyS calls n} {exprSrcWith tyS calls s})"
  | .ok e x => s!"(.ok {tyS e} {exprSrcWith tyS calls x})"
  | .err a x => s!"(.err {tyS a} {exprSrcWith tyS calls x})"
  | .caseResult r e a => s!"(.caseResult {exprSrcWith tyS calls r} {exprSrcWith tyS calls e} {exprSrcWith tyS calls a})"
  | .nil a => s!"(.nil {tyS a})"
  | .cons x xs => s!"(.cons {exprSrcWith tyS calls x} {exprSrcWith tyS calls xs})"
  | .foldl st i xs => s!"(.foldl {exprSrcWith tyS calls st} {exprSrcWith tyS calls i} {exprSrcWith tyS calls xs})"
  | @Expr.wrap _ n fs t x => s!"(.wrap (n := {lq n}) (fs := {lstr fs}) {exprSrcWith tyS calls x})"
  | .unwrap x => s!"(.unwrap {exprSrcWith tyS calls x})"
  | @Expr.call _ σ ρ name body arg =>
    -- #114: a call to an already validated definition refers to its `ir_j`
    -- (validated once, used as a rewrite rule) instead of inlining the body
    match calls.lookup name with
    | some j => s!"(.call {lq name} ir_{j} {exprSrcWith tyS calls arg})"
    | none => s!"(.call {lq name} ({exprSrcWith tyS calls body} : DomainC.IR.Expr [{tyS σ}] {tyS ρ}) {exprSrcWith tyS calls arg})"

/-- Typed IR expression as Lean source, every type written out. -/
def exprSrc (calls : List (String × Nat)) {Γ : Ctx} {τ : Ty} (e : Expr Γ τ) : String :=
  exprSrcWith tySrc calls e

/-- The types written inside an expression (`exprSrcWith`'s `tyS` calls), in
order of appearance. -/
partial def exprTys (calls : List (String × Nat)) {Γ : Ctx} {τ : Ty} : Expr Γ τ → List Ty
  | .var _ | .litBool _ | .litNat _ | .litInt _ | .unit | .enumLit _ => []
  | .enumEq a b | .bin _ a b | .pair a b | .cons a b => exprTys calls a ++ exprTys calls b
  | .let_ e b => exprTys calls e ++ exprTys calls b
  | .ite c t f | .caseSum c t f | .caseOption c t f | .caseResult c t f | .foldl c t f =>
    exprTys calls c ++ exprTys calls t ++ exprTys calls f
  | .un _ a | .fst a | .snd a | .some a | .wrap a | .unwrap a => exprTys calls a
  | .inl b x => b :: exprTys calls x
  | .inr a x => a :: exprTys calls x
  | .ok e x => e :: exprTys calls x
  | .err a x => a :: exprTys calls x
  | .none a | .nil a => [a]
  | @Expr.call _ σ ρ name body arg =>
    match calls.lookup name with
    | some _ => exprTys calls arg
    | none => exprTys calls body ++ [σ, ρ] ++ exprTys calls arg

/-- #230: the long types (source over 200 characters) written inside the
bodies of the `ir_i`, each once, in order of first appearance. They are
declared as `abbrev irty_k : DomainC.IR.Ty` before the definitions, and the
bodies refer to them by name, so the elaborator reads each long type once
instead of at every occurrence. The declared types of the `ir_i` (and hence
every theorem statement) still write all types out. -/
def bodyTypeAbbrevs (bodies : List (List Ty)) : List String :=
  (bodies.flatten.map tySrc).eraseDups.filter (·.length > 200)

/-- Write a type by its abbreviation when it has one. -/
def tyAbbrev (abbrevs : List String) (t : Ty) : String :=
  let s := tySrc t
  match abbrevs.idxOf? s with
  | some k => s!"irty_{k}"
  | none => s

/-- User enums and records mentioned by a type (for generated instances). -/
partial def userTypes : Ty → List Ty
  | t@(.enum _ _) => [t]
  | t@(.named _ cs inner) =>
    if t.isVariant then
      -- #82: the per-constructor records are not Lean types; their fields are
      let leaves := (inner.alternatives cs.length).getD []
      t :: leaves.flatMap fun l => match l with
        | .named _ _ li => userTypes li
        | _ => []
    else t :: userTypes inner
  | .prod a b | .sum a b | .result a b => userTypes a ++ userTypes b
  | .option a | .list a => userTypes a
  | _ => []

def nestConv (xs : List String) : String :=
  match xs with
  | [] => "()"
  | [x] => x
  | _ => "(" ++ ", ".intercalate xs ++ ")"  -- Lean tuples are right-nested

def instanceSrc (k : Nat) : Ty → String
  | t@(.enum n cs) =>
    let arms := (List.range cs.length).zip cs |>.map fun (i, c) => s!"    | @{n}.{c} => ⟨{i}, by decide⟩"
    let lemmas := (List.range cs.length).zip cs |>.map fun (i, c) =>
      s!"@[simp] theorem inst_{k}_c{i} : (DomainC.Verified.ToIR.conv @{n}.{c} : DomainC.IR.Ty.denote {tySrc t}) = ⟨{i}, by decide⟩ := rfl\n" ++
      s!"@[simp] theorem inst_{k}_eq{i} (x : @{n}) : ((DomainC.Verified.ToIR.conv x : DomainC.IR.Ty.denote {tySrc t}) = ⟨{i}, by decide⟩) ↔ x = @{n}.{c} := by\n  cases x <;> decide\n" ++
      s!"@[simp] theorem inst_{k}_eqn{i} (x : @{n}) : ((DomainC.Verified.ToIR.conv x : Fin {cs.length}) = ({i} : Fin {cs.length})) ↔ x = @{n}.{c} := by\n  cases x <;> decide\n" ++
      -- #146: the same by value, for literals whose `Fin` bound is not in
      -- normal form (`Fin (2 + 2)`), reached via `Fin.ext_iff`
      s!"@[simp] theorem inst_{k}_val{i} (x : @{n}) : ((DomainC.Verified.ToIR.conv x : Fin {cs.length}).val = {i}) ↔ x = @{n}.{c} := by\n  cases x <;> decide"
    s!"instance inst_{k} : DomainC.Verified.ToIR @{n} {tySrc t} where\n  conv\n" ++ "\n".intercalate arms ++ "\n" ++ "\n".intercalate lemmas
  | t@(.named n cs inner) =>
    if t.isVariant then
      -- #82: constructor ↦ injection into the nested sum of field tuples
      let leaves := (inner.alternatives cs.length).getD []
      let nAlt := leaves.length
      let inj (i : Nat) (v : String) : String :=
        let core := if i + 1 == nAlt then v else s!"Sum.inl ({v})"
        (List.range (min i (nAlt - 1))).foldl (fun acc _ => s!"Sum.inr ({acc})") core
      let fieldTys (l : Ty) : List Ty := match l with
        | .named _ fs li => (li.components fs.length).getD []
        | _ => []
      let arms := ((List.range nAlt).zip (cs.zip leaves)).map fun (i, (c, l)) =>
        let ftys := fieldTys l
        let xs := (List.range ftys.length).map (s!"f{·}")
        let pat := if xs.isEmpty then s!"@{n}.{c}" else s!"@{n}.{c} {" ".intercalate xs}"
        -- ascribe each field's IR type: instance search is keyed on it
        let val := nestConv ((xs.zip ftys).map fun ((x : String), (ft : Ty)) => s!"(DomainC.Verified.ToIR.conv {x} : DomainC.IR.Ty.denote {tySrc ft})")
        (pat, inj i (if xs.isEmpty then "()" else val), xs)
      let lemmas := ((List.range nAlt).zip arms).map fun (i, (pat, val, xs)) =>
        let q := if xs.isEmpty then "" else s!"∀ {" ".intercalate xs}, "
        s!"@[simp] theorem inst_{k}_v{i} : {q}(DomainC.Verified.ToIR.conv ({pat}) : DomainC.IR.Ty.denote {tySrc t}) = {val} := by
  {if xs.isEmpty then "rfl" else "intros; rfl"}"
      s!"instance inst_{k} : DomainC.Verified.ToIR @{n} {tySrc t} where
  conv
" ++
        "
".intercalate (arms.map fun (pat, val, _) => s!"    | {pat} => {val}") ++ "
" ++ "
".intercalate lemmas
    else
    let fs := cs
    -- #127: ascribe each field's IR type. With one field there is no tuple
    -- to propagate the expected type, and the instance's outParam cannot be
    -- matched against the `named` wrapper.
    let comps := (inner.components fs.length).getD []
    let body := nestConv ((fs.zip comps).map fun (f, c) => s!"(DomainC.Verified.ToIR.conv a.{f} : DomainC.IR.Ty.denote {tySrc c})")
    s!"instance inst_{k} : DomainC.Verified.ToIR @{n} {tySrc t} where\n  conv a := {body}\n" ++
    s!"@[simp] theorem inst_{k}_s (a : @{n}) : (DomainC.Verified.ToIR.conv a : DomainC.IR.Ty.denote {tySrc t}) = {body} := rfl"
  | _ => ""

/-- Tactics splitting a parameter of record type into its fields and
case-splitting enum fields (so IR enum indices meet Lean constructors).
Each tactic must run on *every* goal (#92): a preceding `cases` multiplies
the goals, so callers wrap each one in `all_goals`, never chain with `;`. -/
partial def destructure (v : String) (t : Ty) (k : Nat) : List String :=
  if t.isVariant then  -- #82: split by constructor, naming the fields
    match t with
    | .named _ cs inner =>
      let leaves := (inner.alternatives cs.length).getD []
      let fieldTys (l : Ty) : List Ty := match l with
        | .named _ fs li => (li.components fs.length).getD []
        | _ => []
      let pats := ((List.range leaves.length).zip leaves).map fun (i, l) =>
        let names := (List.range (fieldTys l).length).map fun j => s!"{v}_{k}_{i}_{j}"
        "⟨" ++ ", ".intercalate names ++ "⟩"
      let enumCases := ((List.range leaves.length).zip leaves).flatMap fun (i, l) =>
        ((List.range (fieldTys l).length).zip (fieldTys l)).filterMap fun (j, ft) => match ft with
          | .enum _ _ => some s!"try cases {v}_{k}_{i}_{j}"
          | _ => none
      [s!"rcases {v} with {" | ".intercalate pats}"] ++ enumCases
    | _ => []
  else
  match t with
  | .named _ fs inner =>
    match inner.components fs.length with
    | some cs =>
      let ys := (List.range cs.length).map fun j => s!"{v}_{k}_{j}"
      let cases := (ys.zip cs).filterMap fun (y, c) => match c with
        | .enum _ _ => some s!"cases {y}"
        | _ => none
      let obt := if ys.length == 1 then [] else [s!"obtain ⟨{", ".intercalate ys}⟩ := {v}"]
      obt ++ cases
    | none => []
  | .enum _ _ => [s!"cases {v}"]
  -- #110: split an `Option` parameter, then its payload (in the `some` goal)
  | .option inner =>
    [s!"rcases {v} with _ | {v}_o"] ++ (destructure s!"{v}_o" inner k).map (s!"try " ++ ·)
  | _ => []

/-- Run each tactic on all goals, in order. -/
def onAllGoals (tacs : List String) : List String := tacs.map fun t => s!"all_goals ({t})"

/-- A pattern splitting a record-typed value into fields, recursively (#114):
the term (anonymous constructors) and the variables it binds. Other types
(enums, variants, lists, …) stay one variable. -/
partial def recordPattern (v : String) : Ty → String × List String
  | t@(.named _ fs inner) =>
    if t.isVariant then (v, [v]) else
    match inner.components fs.length with
    | some cs =>
      let parts := ((List.range cs.length).zip cs).map fun (j, c) => recordPattern s!"{v}_{j}" c
      ("⟨" ++ ", ".intercalate (parts.map (·.1)) ++ "⟩", parts.flatMap (·.2))
    | none => (v, [v])
  | _ => (v, [v])

/-- The types of the variables `recordPattern` binds, in order (#173). -/
partial def flatTys : Ty → List Ty
  | t@(.named _ fs inner) =>
    if t.isVariant then [t] else
    match inner.components fs.length with
    | some cs => cs.flatMap flatTys
    | none => [t]
  | t => [t]

/-- The user types a type depends on (strictly inside it). -/
def innerUserTypes (t : Ty) : List Ty := (userTypes t).filter (· != t)

/-- Order types so that every type comes after the types it contains
(#127). Terminates: each round emits at least one type, or the rest is
emitted as is (no dependency cycles arise from non-recursive types). -/
def depOrder (ts : List Ty) : List Ty := Id.run do
  let mut done : List Ty := []
  let mut rest := ts
  for _ in [0:ts.length] do
    let (ready, later) := rest.partition fun t => (innerUserTypes t).all fun u => !rest.contains u || u == t
    if ready.isEmpty then break
    done := done ++ ready
    rest := later
  return done ++ rest

/-- The validation file in parts (#184): the prefix (imports, options,
instances) and, per definition in order, its translation-validation chunk
(`ir_i`, `tv_i`) and its composition chunk (`e2e_i`, `tvc_i`). Joined, they
are exactly the file `validationSource` returns. -/
def validationParts (module : Name) (defs : List Def) (sigs : List Frontend.LeanSig)
    (abbreviate : Bool := true) :
    String × List (String × String × String) :=
  let found := (defs.flatMap fun d => userTypes d.param ++ userTypes d.result).eraseDups
  -- dependencies first: enums, then records innermost-first
  let isEnum : Ty → Bool := fun | .enum _ _ => true | _ => false
  -- #127: a record's instance needs those of the types it contains, so
  -- records are emitted in dependency order (not discovery order)
  let tys := found.filter isEnum ++ depOrder (found.filter (!isEnum ·))
  let insts := (List.range tys.length).zip tys |>.map fun (k, t) => instanceSrc k t
  -- the generated `@[simp]` lemmas of the instances (#114)
  let instLemmas := String.join (((List.range tys.length).zip tys).map fun (k, t) => match t with
    | .named _ cs _ =>
      if t.isVariant then String.join ((List.range cs.length).map fun v => s!", inst_{k}_v{v}") else s!", inst_{k}_s"
    | .enum _ cs => String.join ((List.range cs.length).map fun c => s!", inst_{k}_c{c}")
    | _ => "")
  let indexed := (List.range defs.length).zip defs
  let callsOf (i : Nat) := indexed.filterMap fun (j, dj) => if j < i then some (dj.id, j) else none
  -- (#230: `abbreviate := false` writes every type out, as before; the
  -- self-test compares both)
  let abbrevs := if abbreviate then bodyTypeAbbrevs (indexed.map fun (i, d) => exprTys (callsOf i) d.body) else []
  let abbrevSrc := String.join (((List.range abbrevs.length).zip abbrevs).map fun (k, t) => s!"abbrev irty_{k} : DomainC.IR.Ty := {t}\n\n")
  let thms := indexed |>.filterMap fun (i, d) => do
    let sig ← sigs.find? (·.id == d.id)
    -- #114: calls to definitions validated before this one (callees are
    -- lowered, hence listed, before their callers) use their theorems
    let calls := callsOf i
    let body := exprSrcWith (tyAbbrev abbrevs) calls d.body
    let callees := (calls.map (·.2)).filter fun j => (body.splitOn s!" ir_{j} ").length > 1
    let hcs := callees.map (s!"hc_{·}")
    let hcList0 := String.join (hcs.map (", " ++ ·))
    -- fallback for a fold step whose element is split by constructor (the
    -- callee's theorem no longer applies): unfold the callee on both sides
    let calleeUnfold := String.join (callees.map fun j =>
      s!", ir_{j}" ++ ((indexed.find? (·.1 == j)).bind (fun (_, dj) => (sigs.find? (·.id == dj.id)).map (", " ++ ·.decl.toString))).getD "")
    let xs := (List.range sig.params.length).map (s!"x{·}")
    let binders := " ".intercalate ((xs.zip sig.params).map fun (x, t) => s!"({x} : {t})")
    let arg := if xs.isEmpty then "()" else nestConv xs
    let conv := s!"(DomainC.Verified.ToIR.conv {arg})"
    let envS := if xs.isEmpty then "(DomainC.IR.Env.cons (τ := .unit) () .nil)" else s!"(.cons {conv} .nil)"
    let app := if xs.isEmpty then s!"@{sig.decl}" else s!"(@{sig.decl} {" ".intercalate xs})"
    let quant := if xs.isEmpty then "" else s!"∀ {binders}, "
    let part1 := s!"def ir_{i} : DomainC.IR.Expr [{tySrc d.param}] {tySrc d.result} :=\n  {body}\n\n"
    let part2 := s!"theorem tv_{i} : {quant}(ir_{i}).eval {envS} = DomainC.Verified.ToIR.conv {app} := by\n"
    let argTys : List Ty := match d.param.components xs.length with
      | some cs => if xs.isEmpty then [] else cs
      | none => []
    -- each callee's theorem, with its argument in the simp normal form the
    -- caller's argument reaches (records split into fields)
    let convNorm := "DomainC.Verified.conv_prod, DomainC.Verified.conv_list, DomainC.Verified.conv_nat, DomainC.Verified.conv_int, DomainC.Verified.conv_bool, DomainC.Verified.conv_nat_eq_id, DomainC.Verified.conv_int_eq_id, DomainC.Verified.conv_bool_eq_id, List.map_id_fun, id_eq" ++ instLemmas
    -- #173: a callee's theorem quantifies over its enum arguments (`conv x`),
    -- but a caller passing a constant has an IR literal there: add the
    -- theorem specialised to each constructor (all combinations, at most 64)
    let combosOf (j : Nat) : List (List (Option String)) :=
      match indexed.find? (·.1 == j) with
      | none => []
      | some (_, dj) =>
        let n := (sigs.find? (·.id == dj.id)).map (·.params.length) |>.getD 0
        -- only parameters that are enums themselves: an enum field inside a
        -- record argument is not specialised (that multiplies the rewrite
        -- rules of every record-taking helper and exhausts the heartbeats)
        let comps := if n == 0 then [] else (dj.param.components n).getD []
        let choices : List (List (Option String)) := comps.flatMap fun t => match t with
          | .enum en ctors => [ctors.map fun c => some s!"@{en}.{c}"]
          | _ => (flatTys t).map fun _ => [none]
        let combos := choices.foldr (fun opts acc => opts.flatMap fun o => acc.map (o :: ·)) [[]]
        if combos.length > 1 && combos.length ≤ 64 then combos else []
    let specSrc (j : Nat) : String := String.join (((List.range (combosOf j).length).zip (combosOf j)).map fun (m, combo) =>
      let idx := List.range combo.length
      let binders := (idx.zip combo).filterMap fun (q, o) => if o.isNone then some s!"a{q}" else none
      let args := (idx.zip combo).map fun (q, o) => o.getD s!"a{q}"
      let lam := if binders.isEmpty then s!"hc_{j} {" ".intercalate args}" else s!"fun {" ".intercalate binders} => hc_{j} {" ".intercalate args}"
      s!"  have hc_{j}_s{m} := {lam}\n  try simp only [{convNorm}] at hc_{j}_s{m}\n")
    -- #179: a constant argument containing enums (a record literal
    -- `⟨.a, n⟩`, `some .a`, `[.a, .b]`) is an IR literal on one side and a
    -- Lean constructor on the other, so the callee's theorem does not apply
    -- forwards. As a last step, rewrite the Lean calls back into IR calls
    -- with the callee's theorems (`← hc_j`) and close the rest, which then
    -- differs only by unfolding `ToIR.conv`, by `rfl` (kernel-checked).
    let lateS := if callees.isEmpty then "" else
      s!"  all_goals try ((simp only [{", ".intercalate (callees.map (s!"← hc_{·}"))}]); rfl)\n"
    let hcList := hcList0 ++ String.join (callees.flatMap fun j => (List.range (combosOf j).length).map (s!", hc_{j}_s{·}"))
    let haveS := String.join (callees.map fun j => s!"  have hc_{j} := @tvc_{j}\n  try simp only [{convNorm}] at hc_{j}\n" ++ specSrc j)
    let introS := (if xs.isEmpty then "" else s!"  intro {" ".intercalate xs}\n") ++ haveS
    -- #95: split records first, unfold once, then case-split enum fields one
    -- at a time, simplifying after each split so that branches are pruned
    -- before the next split (instead of simplifying the full product of cases).
    let tacs := ((xs.zip argTys).zip (List.range xs.length)).flatMap fun ((x, t), k) => destructure x t k
    let obtains := tacs.filter (·.startsWith "obtain")
    let splits := tacs.filter (!·.startsWith "obtain")
    -- folds over lists: element and accumulator split like the parameters
    let elemTy := argTys.findSome? fun t => match t with | .list e => some e | _ => none
    -- With a fold, a `simp` between splits would normalise the fold's step
    -- function out of the shape `foldl_conv'` expects: split first there.
    let progressive := elemTy.isNone
    let simpS := s!"DomainC.IR.Expr.eval, DomainC.IR.Env.get, DomainC.IR.BinOp.eval, DomainC.IR.UnOp.eval, ir_{i}, {sig.decl}{hcList}"
    -- #114: with callees, normalise the arguments' representation in the
    -- same pass, so their theorems apply before enum parameters are split
    -- (not for folds over a list parameter: `foldl_conv'` needs the fold's
    -- step in its unnormalised shape)
    let normS := if callees.isEmpty || !progressive then "" else ", " ++ convNorm
    let unfoldS := s!"  all_goals (simp only [{simpS}, DomainC.Verified.conv_ite{normS}]; try simp only [List.foldl_map, List.map_id_fun, id_eq])\n"
    let part3 :=
      if progressive then
        let destrS := String.join ((onAllGoals obtains).map fun t => s!"  {t}\n")
        let splitS := String.join (splits.map fun t => s!"  all_goals ({t}) <;> (try simp)\n")
        introS ++ destrS ++ unfoldS ++ splitS
      else
        introS ++ String.join ((onAllGoals (obtains ++ splits)).map fun t => s!"  {t}\n") ++ unfoldS
    let foldStep := match elemTy with
      | some et =>
        let dd := "; ".intercalate (onAllGoals (destructure "fa" d.result 90 ++ destructure "fe" et 91))
        let dd := if dd == "" then "skip" else dd
        -- #114: when the step calls a validated definition, splitting only
        -- the accumulator keeps the element as `conv fe` for its theorem
        let ddAcc := "; ".intercalate (onAllGoals ((destructure "fa" d.result 90).filter (·.startsWith "obtain")))
        let ddAcc := if ddAcc == "" then "skip" else ddAcc
        s!"  all_goals try (apply DomainC.Verified.foldl_conv' <;> first | (intro fa fe; {ddAcc}; all_goals simp [{simpS}]; done) | (intro fa fe; {dd}; all_goals (simp [{simpS}{calleeUnfold}] <;> try ((repeat' split) <;> simp_all <;> try omega))) | simp [{simpS}{calleeUnfold}])\n"
      | none => ""
    -- #110: a `match` on an `if` (e.g. a lookup returning `Option`): split both
    -- matches, then the `if`s in the resulting equations, so both sides are
    -- resolved by the same conditions (all or nothing: otherwise unchanged)
    -- #111: folds produced by desugaring list operations become the library
    -- functions again before the generic simplification. `dsimp` first: it
    -- also reduces environment lookups inside `Decidable` instances, which
    -- `simp` leaves alone and which would otherwise mention the accumulator.
    let desugarS := ", ".intercalate (["foldl_cons_map", "foldl_cons_filter", "foldl_or_any", "foldl_and_all", "foldl_find_rev",
      "foldl_cons_filter_prop", "foldl_cons_filter_not", "foldl_find_rev_prop", "foldr_find", "foldr_find_prop", "foldl_cons_filter_map_prop", "foldl_cons_filter_map_not"].flatMap fun l => [s!"DomainC.Verified.{l}", s!"DomainC.Verified.{l}_ir"]) ++
      ", List.map_reverse, List.reverse_reverse, List.map_map, List.filter_map, List.any_map, List.all_map, List.find?_map, Function.comp_def, Option.or_none, DomainC.Verified.conv_option_map"
    let part4 := foldStep ++ s!"  all_goals try dsimp only [{simpS}]\n  all_goals try simp only [{desugarS}]\n  all_goals try simp [{desugarS}{hcList}]\n  all_goals try ((intros; (repeat' split) <;> simp_all <;> try omega); done)\n  all_goals first | done | ((repeat' split) <;> (repeat' (first | (split at *) | done)) <;> (try simp_all) <;> (try subst_vars) <;> (try simp_all) <;> (try (rename_i e; subst e)) <;> simp_all <;> try omega; done) | (split <;> (repeat' (first | (split at *) | done)) <;> (try simp_all) <;> (try subst_vars) <;> (try simp_all) <;> (try (rename_i e; subst e)) <;> simp_all <;> try omega; done) | skip\n  all_goals try ((repeat' split) <;> (try subst_vars) <;> simp_all <;> try omega)\n  all_goals ((repeat' (first | (split at *) | done)) <;> (try subst_vars) <;> (try dsimp only [DomainC.IR.Ty.denote] at *) <;> (try omega) <;> (try simp_all) <;> (try omega))\n  all_goals try ((intros; split <;> simp_all); done)\n  all_goals (try simp only [Fin.ext_iff] at *) <;> (try simp_all)\n{lateS}\n"
    -- (#146, last line: an enum compared with a literal whose `Fin` bound is
    -- unnormalised, e.g. `conv r.st = (1 : Fin (2 + 2))`, is compared by value)
    -- (previous line: a value split out of an `Option` is substituted, and its
    -- IR-typed projections unfolded, so `omega` sees plain `Nat` facts)
    -- composition with the verified backend: Lean definition ↦ JExpr semantics
    let part5 := s!"theorem e2e_{i} : {quant}DomainC.Verified.evalJ (DomainC.Verified.encEnv {envS}) (DomainC.Verified.compile (ir_{i})) = some (DomainC.Verified.encode _ (DomainC.Verified.ToIR.conv {app})) := by\n"
    let part6 := s!"  intros\n  rw [← tv_{i}]\n  exact DomainC.Verified.compile_correct _ _ (by decide)\n"
    -- #114: the theorem in the form callers rewrite with
    let part7 :=
      if xs.isEmpty then s!"theorem tvc_{i} : (ir_{i}).eval (DomainC.IR.Env.cons (τ := .unit) () .nil) = DomainC.Verified.ToIR.conv @{sig.decl} := tv_{i}\n\n"
      else
        let pats := ((xs.zip argTys).zip sig.params).map fun ((x, t), lt) =>
          let (tm, vs) := recordPattern x t
          (if vs.length == 1 && vs == [x] then tm else s!"({tm} : {lt})", vs)
        let vars := pats.flatMap (·.2)
        let tms := pats.map (·.1)
        s!"theorem tvc_{i} : ∀ {" ".intercalate vars}, (ir_{i}).eval (.cons (DomainC.Verified.ToIR.conv {nestConv tms}) .nil) = DomainC.Verified.ToIR.conv (@{sig.decl} {" ".intercalate tms}) := by\n  intros; exact tv_{i} {" ".intercalate (xs.map fun _ => "_")}\n\n"
    -- #186: one variant parameter (a command or an event): prove the theorem
    -- per constructor (`tv_i_k`, independent theorems Lean can elaborate in
    -- parallel) and assemble `tv_i` from them by `cases`. The statement of
    -- `tv_i` (and so `e2e_i`, `tvc_i`) is unchanged.
    let variantIdx := (List.range argTys.length).filter fun q => match argTys[q]? with
      | some t => t.isVariant && (match t with | .named _ cs _ => cs.length ≥ 2 | _ => false)
      | none => false
    let perCtor : Option String := match progressive, variantIdx with
      | true, [q] => match argTys[q]? with
        | some (.named vn cs inner) =>
          let leaves := (inner.alternatives cs.length).getD []
          let nFields (l : Ty) : Nat := match l with
            | .named _ fs li => ((li.components fs.length).getD []).length
            | _ => 0
          let xq := s!"x{q}"
          let lemma := fun (k : Nat) (c : String) (l : Ty) =>
            let fs := (List.range (nFields l)).map fun j => s!"{xq}_{q}_{k}_{j}"
            let ctorTm := if fs.isEmpty then s!"@{vn}.{c}" else s!"(@{vn}.{c} {" ".intercalate fs})"
            let xsK := xs.map fun x => if x == xq then ctorTm else x
            let bindK := (xs.zip sig.params).flatMap fun (x, t) => if x == xq then fs else [s!"({x} : {t})"]
            let quantK := if bindK.isEmpty then "" else s!"∀ {" ".intercalate bindK}, "
            let introK := (xs.flatMap fun x => if x == xq then fs else [x])
            let enumK := splits.filter fun t => t.startsWith s!"try cases {xq}_{q}_{k}_"
            let otherSplits := splits.filter fun t => !(t.startsWith s!"rcases {xq} ") && !(t.startsWith s!"try cases {xq}_")
            let splitK := String.join ((enumK ++ otherSplits).map fun t => s!"  all_goals ({t}) <;> (try simp)\n")
            let destrK := String.join ((onAllGoals obtains).map fun t => s!"  {t}\n")
            s!"theorem tv_{i}_{k} : {quantK}(ir_{i}).eval (.cons (DomainC.Verified.ToIR.conv {nestConv xsK}) .nil) = DomainC.Verified.ToIR.conv (@{sig.decl} {" ".intercalate xsK}) := by\n" ++
              (if introK.isEmpty then "" else s!"  intro {" ".intercalate introK}\n") ++ haveS ++ destrK ++ unfoldS ++ splitK ++ part4
          let lemmas := String.join (((List.range cs.length).zip (cs.zip leaves)).map fun (k, (c, l)) => lemma k c l)
          let arms := ((List.range cs.length).zip (cs.zip leaves)).map fun (k, (c, l)) =>
            let as := (List.range (nFields l)).map (s!"a{·}")
            let args := xs.flatMap fun x => if x == xq then as else [x]
            s!"  | {c}{String.join (as.map (" " ++ ·))} => exact tv_{i}_{k} {" ".intercalate args}"
          some (lemmas ++ part2 ++ s!"  intro {" ".intercalate xs}\n  cases {xq} with\n" ++ "\n".intercalate arms ++ "\n\n")
        | _ => none
      | _, _ => none
    pure (d.id, part1 ++ (perCtor.getD (part2 ++ part3 ++ part4)), part5 ++ part6 ++ part7)
  (s!"import {module}\nimport DomainC.Verified.ToIR\nimport DomainC.Verified.Compile\n\nset_option maxHeartbeats 2000000\nset_option Elab.async true\nset_option linter.unusedSimpArgs false\n\n" ++
    "\n\n".intercalate insts ++ "\n\n" ++ abbrevSrc, thms)

/-- Generate the validation file for an entry. -/
def validationSource (module : Name) (defs : List Def) (sigs : List Frontend.LeanSig) : String :=
  let (pre, thms) := validationParts module defs sigs
  pre ++ "\n".intercalate (thms.map fun (_, a, b) => a ++ b)

/-- Elaborate the validation file; every `tv_i` must exist, be error-free and
pass the axiom audit. Returns (all validated?, messages). -/
def validateLoweringTimed (module : Name) (defs : List Def) (sigs : List Frontend.LeanSig)
    (onSuccess : Environment → IO Unit := fun _ => pure ()) :
    IO (Bool × List String × List (String × Nat)) := do
  let (pre, thms) := validationParts module defs sigs
  -- #184: the same commands in the same order, elaborated chunk by chunk so
  -- each definition's translation validation and composition can be timed.
  -- #231: the chunks' proofs run in parallel; each timing is the latency of
  -- its chunk (they overlap), and "total (elapsed)" is the whole
  let chunks := ("instances", pre) :: thms.flatMap fun (id, a, b) => [(s!"tv {id}", a), (s!"e2e {id}", b)]
  let (r, timings0, elapsed) ← Verification.elabChunksOverlapped chunks "<ir-validation>" `DomainC.IRValidation
  let timings := timings0 ++ [("total (elapsed)", elapsed)]
  let mut msgs : List String := []
  for m in r.messages do
    if m.severity == .error then msgs := msgs ++ [(← m.toString).trimRight]
  let mut ok := msgs.isEmpty
  let mut failed : List String := []
  for (i, d) in (List.range defs.length).zip defs do
    for pre in ["tv_", "e2e_"] do
      let n := Name.mkSimple s!"{pre}{i}"
      match Verification.auditConst r.env n with
      | .ok _ => pure ()
      | .missing => ok := false; msgs := msgs ++ [s!"{pre}{i} missing"]; failed := failed ++ [d.id]
      | .rejected _ bad => ok := false; msgs := msgs ++ [s!"{pre}{i} uses {bad.toList}"]; failed := failed ++ [d.id]
  -- #175: name the Lean definitions first (tv_i alone says nothing to a user)
  let names := failed.eraseDups
  if !names.isEmpty then msgs := s!"failed for {", ".intercalate names}" :: msgs
  -- #217: e.g. store the declarations for a later kernel re-check
  if ok then onSuccess r.env
  return (ok, msgs, timings)

def validateLowering (module : Name) (defs : List Def) (sigs : List Frontend.LeanSig) :
    IO (Bool × List String) := do
  let (ok, msgs, _) ← validateLoweringTimed module defs sigs
  return (ok, msgs)

end DomainC.Verified
