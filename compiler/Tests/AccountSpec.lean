import Account
/-! Boundary behaviour of the *source* Lean definitions (kernel-checked by
`decide`). The e2e differential test asserts the same values for the IR
evaluator and the generated TypeScript, linking all three. -/
open Domain.Account

example : withdraw 0 ⟨0, false⟩ = .ok ⟨0, false⟩ := by rfl
example : withdraw 1 ⟨0, false⟩ = .error .insufficientFunds := by rfl
example : withdraw 10 ⟨10, false⟩ = .ok ⟨0, false⟩ := by rfl
example : withdraw 11 ⟨10, false⟩ = .error .insufficientFunds := by rfl
example : withdraw 3 ⟨10, true⟩ = .error .frozen := by rfl
example : withdraw 1 ⟨9007199254740993, false⟩ = .ok ⟨9007199254740992, false⟩ := by rfl
example : withdraw 9007199254740993 ⟨9007199254740993, false⟩ = .ok ⟨0, false⟩ := by rfl
example : deposit 9007199254740993 ⟨9007199254740993, false⟩ = .ok ⟨18014398509481986, false⟩ := by rfl
example : deposit 0 ⟨0, true⟩ = .error .frozen := by rfl
example : netChange 3 10 = -7 := by rfl
example : netChange 9007199254740993 0 = 9007199254740993 := by rfl
