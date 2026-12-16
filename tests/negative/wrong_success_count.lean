-- MUST FAIL: the plan's §5 listing (5 successes) does not satisfy 6.
-- EXPECT: Tactic `decide` proved that the proposition
import Order
open Domain.Order
theorem five : machine.successCount = 5 := by decide
