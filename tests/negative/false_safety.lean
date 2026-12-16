-- MUST FAIL: shipped orders can be cancelled is false and cannot be proved by decide/rfl.
-- EXPECT: is not definitionally equal to the right-hand side
import Order
open Domain.Order
theorem shipped_can_cancel : step .shipped .cancel = .ok .cancelled := by rfl
