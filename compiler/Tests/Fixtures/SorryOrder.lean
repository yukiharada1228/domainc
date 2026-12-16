import Order
/-!
Negative fixture: an Order spec whose safety proof uses `sorry`.
It elaborates (with a warning) but MUST be rejected by the axiom audit.
-/
namespace Test.SorryOrder
open DomainC Domain.Order

theorem bogus : step .shipped .cancel = .ok .cancelled := by sorry

def spec : Spec where
  machine := machine
  Inv := fun _ => True
  initialInv := trivial
  preserves := fun _ _ _ _ _ => by sorry

end Test.SorryOrder
