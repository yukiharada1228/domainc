import Lean
import DomainC.Model.Finite
/-!
# `derive_finite_enum T` (D23, #45)

Generates `instance : DomainC.FiniteEnum T` for an inductive type whose
constructors all take no arguments (and that has no parameters/indices):
`all` lists the constructors in declaration order, `ident` maps each to its
constructor name as a **string literal** (required by kernel extraction,
ADR-0016), and the three proof fields are discharged by `decide`, i.e. they
are checked by the kernel like hand-written instances. Types with
constructor arguments are rejected with an error; write those instances by
hand (see `examples/expense/Expense.lean`, `Command`).
-/
namespace DomainC
open Lean Elab Command

elab "derive_finite_enum " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n
    | throwError "derive_finite_enum: {n} is not an inductive type"
  unless iv.numParams == 0 && iv.numIndices == 0 && iv.levelParams.isEmpty do
    throwError "derive_finite_enum: {n} must have no parameters, indices or universe parameters"
  if iv.ctors.isEmpty then
    throwError "derive_finite_enum: {n} has no constructors"
  for c in iv.ctors do
    let some (.ctorInfo cv) := env.find? c | throwError "derive_finite_enum: bad constructor {c}"
    unless cv.numFields == 0 do
      throwError "derive_finite_enum: constructor {c} takes arguments; write the FiniteEnum instance by hand"
  let ident (c : Name) : String := match c with
    | .str _ s => s
    | _ => c.toString
  for c in iv.ctors do
    let s := ident c
    let ok := match s.toList with
      | ch :: cs => ch.isAlpha && ch.toNat < 128 && cs.all fun d => d.isAlphanum && d.toNat < 128
      | [] => false
    unless ok do
      throwError "derive_finite_enum: constructor name '{s}' is not an ASCII identifier [A-Za-z][A-Za-z0-9]*"
  let all := ", ".intercalate (iv.ctors.map fun c => s!"@{c}")
  let arms := "\n".intercalate (iv.ctors.map fun c => s!"    | @{c} => {repr (ident c)}")
  let src := s!"instance : DomainC.FiniteEnum @{n} where\n  all := [{all}]\n  ident\n{arms}\n  complete := by intro a; cases a <;> decide\n  nodup := by decide\n  identsNodup := by decide"
  match Parser.runParserCategory env `command src with
  | .ok stx => elabCommand stx
  | .error e => throwError "derive_finite_enum: internal parse error: {e}\n{src}"

end DomainC
