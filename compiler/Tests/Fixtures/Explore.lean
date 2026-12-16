import Order
/-! Invariant checkers for exploration tests (D12). -/
namespace Test.Explore
open Domain.Order
/-- Violated: `shipped` is reachable (shortest: submit, approve, ship). -/
def neverShipped (s : OrderState) : Bool := s != .shipped
/-- Holds everywhere. -/
def anything (_ : OrderState) : Bool := true
end Test.Explore
