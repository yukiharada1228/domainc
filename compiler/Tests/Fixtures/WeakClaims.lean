import Order
/-! Negative fixtures for the audit (P3 review):
* a "safety" theorem whose statement is unrelated to the entry (`True`);
* a spec with a non-trivial invariant whose preservation proof uses `sorry`
  while the initial-state proof is fine (field-level reporting). -/
namespace Test.WeakClaims
open DomainC Domain.Order

theorem trueClaim : True := trivial

def notShipped : OrderState → Prop := fun s => s ≠ .shipped

def badSpec : Spec where
  machine := machine
  Inv := notShipped
  initialInv := by show OrderState.draft ≠ OrderState.shipped; decide
  preserves := by sorry

end Test.WeakClaims
