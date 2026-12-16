import Account
/-! Fixture (NOT part of the Lake build): a false obligation whose proof
leaves an unsolved goal. `domainc verify` must report it by obligation id. -/
namespace Test.BrokenProof
open Domain.Account

theorem withdraw_never_fails (a : Account) : ∃ a', withdraw 1 a = .ok a' := by
  unfold withdraw

theorem fine (a : Account) (h : a.frozen = true) : withdraw 1 a = .error .frozen :=
  frozen_blocks_withdraw 1 a h

end Test.BrokenProof
