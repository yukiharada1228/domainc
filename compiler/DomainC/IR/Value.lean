import Lean.Data.Json
import DomainC.IR.Json
/-!
# JSON encoding of IR values (fixtures and differential tests, ADR-0006/0014)

| type | JSON |
|---|---|
| bool | `true`/`false` |
| unit | `null` |
| nat | `{"$nat": "<decimal>"}` |
| int | `{"$int": "<decimal>"}` |
| enum | `"<ctor>"` |
| prod | `[a, b]` |
| sum | `{"_tag":"Inl","value":a}` / `{"_tag":"Inr","value":b}` |
| option | `{"_tag":"None"}` / `{"_tag":"Some","value":a}` |
| result | `{"_tag":"Ok","value":a}` / `{"_tag":"Error","error":e}` |

The same shapes are produced and accepted by the generated TypeScript.
-/
namespace DomainC.IR
open Lean

def Ty.encode : (τ : Ty) → τ.denote → Json
  | .bool, b => Json.bool b
  | .unit, _ => Json.null
  | .nat, n => Json.mkObj [("$nat", toString n)]
  | .int, i => Json.mkObj [("$int", toString i)]
  | .enum _ cs, i => Json.str ((cs[i.val]?).getD "")
  | .prod a b, (x, y) => Json.arr #[a.encode x, b.encode y]
  | .sum a _, .inl x => Json.mkObj [("_tag", "Inl"), ("value", a.encode x)]
  | .sum _ b, .inr y => Json.mkObj [("_tag", "Inr"), ("value", b.encode y)]
  | .option _, .none => Json.mkObj [("_tag", "None")]
  | .option a, .some x => Json.mkObj [("_tag", "Some"), ("value", a.encode x)]
  | .result _ a, .ok x => Json.mkObj [("_tag", "Ok"), ("value", a.encode x)]
  | .result e _, .error x => Json.mkObj [("_tag", "Error"), ("error", e.encode x)]

def Ty.decode : (τ : Ty) → Json → Except String τ.denote
  | .bool, j => j.getBool?
  | .unit, j => if j == Json.null then pure () else throw "expected null"
  | .nat, j => do parseNatStr (← j.getObjValAs? String "$nat")
  | .int, j => do parseIntStr (← j.getObjValAs? String "$int")
  | .enum n cs, j => do
    let s ← j.getStr?
    match cs.idxOf? s with
    | some i => if h : i < cs.length then pure ⟨i, h⟩ else throw "unreachable"
    | none => throw s!"'{s}' is not a constructor of {n}"
  | .prod a b, j => do
    let arr ← j.getArr?
    unless arr.size == 2 do throw "expected a pair"
    return (← a.decode arr[0]!, ← b.decode arr[1]!)
  | .sum a b, j => do
    match ← j.getObjValAs? String "_tag" with
    | "Inl" => return .inl (← a.decode (← j.getObjVal? "value"))
    | "Inr" => return .inr (← b.decode (← j.getObjVal? "value"))
    | t => throw s!"bad sum tag {t}"
  | .option a, j => do
    match ← j.getObjValAs? String "_tag" with
    | "None" => return .none
    | "Some" => return .some (← a.decode (← j.getObjVal? "value"))
    | t => throw s!"bad option tag {t}"
  | .result e a, j => do
    match ← j.getObjValAs? String "_tag" with
    | "Ok" => return .ok (← a.decode (← j.getObjVal? "value"))
    | "Error" => return .error (← e.decode (← j.getObjVal? "error"))
    | t => throw s!"bad result tag {t}"

/-- Evaluate a checked definition on a JSON-encoded argument. -/
def Def.evalJson (d : Def) (arg : Json) : Except String Json := do
  let v ← d.param.decode arg
  return d.result.encode (d.body.eval (.cons v .nil))

end DomainC.IR
