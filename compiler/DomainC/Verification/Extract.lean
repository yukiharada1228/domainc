import Lean
import DomainC.Model.MachineData
import DomainC.Model.Spec
/-!
# Extracting machine data from the audited environment

Builds `Machine.toData (Spec.machine c)` for a registered constant `c` and
reduces it with the **kernel's** `whnf` in the audited `.olean`
environment. Kernel reduction uses only definitions (it ignores
`@[implemented_by]`/`@[extern]` and any compiled code) and needs no
meta-level extensions. Only literal strings, booleans, lists and pairs are
accepted in the result; anything else is an error.
-/
namespace DomainC.Verification
open Lean

abbrev KM := ReaderT Environment (Except String)

def kwhnf (e : Expr) : KM Expr := do
  match Kernel.whnf (← read) {} e with
  | .ok r => pure r
  | .error _ => throw s!"kernel reduction failed"

def decodeString (e : Expr) : KM String := do
  match ← kwhnf e with
  | .lit (.strVal s) => return s
  | r => throw s!"identifiers must reduce to string literals (write them as literals, not computed strings); got {r}"

def decodeBool (e : Expr) : KM Bool := do
  let r ← kwhnf e
  if r.isConstOf ``Bool.true then return true
  if r.isConstOf ``Bool.false then return false
  throw s!"expected a Bool literal, got {r}"

/-- Decode a list; `fuel` bounds its length (no unbounded recursion). -/
def decodeList {α : Type} (f : Expr → KM α) : Nat → Expr → KM (List α)
  | 0, _ => throw "list too long"
  | fuel + 1, e => do
    let r ← kwhnf e
    match r.getAppFn.constName?, r.getAppArgs with
    | some ``List.nil, _ => return []
    | some ``List.cons, #[_, h, t] => return (← f h) :: (← decodeList f fuel t)
    | _, _ => throw s!"expected a list, got {r}"

def decodePair {α β : Type} (f : Expr → KM α) (g : Expr → KM β) (e : Expr) : KM (α × β) := do
  let r ← kwhnf e
  match r.getAppFn.constName?, r.getAppArgs with
  | some ``Prod.mk, #[_, _, a, b] => return (← f a, ← g b)
  | _, _ => throw s!"expected a pair, got {r}"

def maxRows : Nat := 100000

def extractMachineData (env : Environment) (specConst : Name) : IO (Except String MachineData) := do
  let m := mkApp (mkConst ``DomainC.Machine.toData) (mkApp (mkConst ``DomainC.Spec.machine) (mkConst specConst))
  let f (n : Name) := mkApp (mkConst (``DomainC.MachineData ++ n)) m
  let str := decodeString
  let strs := decodeList decodeString maxRows
  let act : KM MachineData := do
    return {
      stateName := ← str (f `stateName), commandName := ← str (f `commandName),
      errorName := ← str (f `errorName), states := ← strs (f `states),
      commands := ← strs (f `commands), errors := ← strs (f `errors),
      initial := ← str (f `initial),
      rows := ← decodeList (decodePair str (decodePair str (decodePair decodeBool str))) maxRows (f `rows),
      eventName := ← str (f `eventName), events := ← strs (f `events),
      rowEvents := ← decodeList strs maxRows (f `rowEvents),
      evolveRows := ← decodeList (decodePair str (decodePair str str)) maxRows (f `evolveRows) }
  return act.run env

/-- Identifiers of states violating the Bool checker `checker` (a constant
of type `(Spec.machine c).State → Bool`), by kernel reduction. -/
def extractBadStates (env : Environment) (specConst checker : Name) : IO (Except String (List String)) := do
  let e := mkApp2 (mkConst ``DomainC.Machine.badStates) (mkApp (mkConst ``DomainC.Spec.machine) (mkConst specConst)) (mkConst checker)
  return (decodeList decodeString maxRows e).run env

end DomainC.Verification
