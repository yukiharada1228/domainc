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

def natSamples : List Nat := [0, 1, 2, 9007199254740993]
def intSamples : List Int := [-9007199254740993, -1, 0, 1, 2]

/-- Cartesian combination, truncated to `cap` elements. -/
def pairs {α β : Type} (cap : Nat) (xs : List α) (ys : List β) : List (α × β) :=
  (xs.flatMap fun x => ys.map fun y => (x, y)).take cap

/-- Boundary samples of a type as JSON values (`cap` bounds the size). -/
partial def samples (cap : Nat) : Ty → List Json
  | .bool => [Json.bool false, Json.bool true]
  | .unit => [Json.null]
  | .nat => natSamples.map fun n => Json.mkObj [("$nat", toString n)]
  | .int => intSamples.map fun i => Json.mkObj [("$int", toString i)]
  | .enum _ cs => cs.map Json.str
  | .prod a b => (pairs cap (samples cap a) (samples cap b)).map fun (x, y) => Json.arr #[x, y]
  | .sum a b =>
    ((samples cap a).map fun x => Json.mkObj [("_tag", "Inl"), ("value", x)]) ++
    ((samples cap b).map fun y => Json.mkObj [("_tag", "Inr"), ("value", y)]) |>.take cap
  | .option a => (Json.mkObj [("_tag", "None")] :: (samples cap a).map fun x => Json.mkObj [("_tag", "Some"), ("value", x)]).take cap
  | .result e a =>
    ((samples cap a).map fun x => Json.mkObj [("_tag", "Ok"), ("value", x)]) ++
    ((samples cap e).map fun x => Json.mkObj [("_tag", "Error"), ("error", x)]) |>.take cap
  | .named _ fs t =>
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

/-- Fixtures for exported IR definitions. -/
def irFixtures (defs : List Def) (capPerDef : Nat := 64) : Json :=
  let cases := defs.filter (·.export_) |>.flatMap fun d =>
    (samples capPerDef d.param).take capPerDef |>.filterMap fun arg =>
      match d.evalJson arg with
      | .ok v => some (Json.mkObj [("fn", tsName d.id), ("decl", d.id), ("arg", arg), ("expected", v)])
      | .error _ => none
  Json.mkObj [("kind", "ir"), ("cases", Json.arr cases.toArray)]

/-- Fixtures for a finite machine: every table row with its events. -/
def machineFixtures (d : MachineData) : Json :=
  let evs := if d.rowEvents.length == d.rows.length then d.rowEvents else d.rows.map fun _ => []
  let cases := (d.rows.zip evs).map fun ((s, c, ok, t), es) =>
    Json.mkObj [("state", s), ("command", c),
      ("expected", if ok then Json.mkObj [("ok", t)] else Json.mkObj [("error", t)]),
      ("events", Json.arr (es.toArray.map Json.str))]
  Json.mkObj [("kind", "machine"), ("stateType", d.stateName), ("commandType", d.commandName),
    ("cases", Json.arr cases.toArray)]

end DomainC.TestGen
