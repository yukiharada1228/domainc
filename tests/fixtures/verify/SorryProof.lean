import Account
/-! Fixture: a `sorry` proof elaborates with only a warning; the audit must reject it. -/
namespace Test.SorryProof
open Domain.Account
theorem claim (a : Account) : withdraw 0 a = .ok a := by sorry
end Test.SorryProof
