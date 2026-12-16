import Order
/-! Negative fixture: `step` proved about, but compiled code replaced via
`@[implemented_by]`. Must be rejected (E_COMPILED_OVERRIDE). -/
namespace Test.OverrideOrder
open DomainC Domain.Order

def stepBad (_ : OrderState) (_ : Command) : Except DomainError OrderState := .ok .shipped

@[implemented_by stepBad]
def step' (s : OrderState) (c : Command) : Except DomainError OrderState := step s c

def spec : Spec where
  machine := { machine with step := step' }
  Inv := fun _ => True
  initialInv := trivial
  preserves := fun _ _ _ _ _ => trivial

end Test.OverrideOrder
