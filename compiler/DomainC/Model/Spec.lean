import DomainC.Model.Machine
/-!
# Registered domain specifications

A `Spec` packages a `Machine` together with the *required* proof obligations
(initial invariant, preservation) as typed proof fields.
Business-safety obligations are separate theorem constants listed in the
registry; the worker audits each one and reports its kernel-checked type. A `Spec` value therefore cannot be constructed unless
Lean elaborates those proofs; however `sorry` still elaborates (with a
warning), so the worker additionally audits the axioms of the registered
constant (see `DomainC.Verification.Audit`). Warnings alone are never treated
as evidence of verification.
-/
namespace DomainC

structure Spec where
  machine : Machine
  /-- Model invariant on states. -/
  Inv : machine.State → Prop
  initialInv : Inv machine.initial
  preserves : ∀ s c s', Inv s → machine.step s c = .ok s' → Inv s'

end DomainC
