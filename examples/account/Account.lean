/-!
# Account example (P2)

Pure logic with data: balances are `Nat` (never negative by type), amounts
arrive as `Nat` (external negative input is rejected by the generated
decoder before reaching this logic), and failures are typed `Except`.
`withdraw`, `deposit` and `netChange` are lowered to IR (allow-list
frontend) and compiled to TypeScript; the theorems below are kernel-checked.
-/
namespace Domain.Account

inductive AccountError where
  | insufficientFunds
  | frozen
  deriving DecidableEq, Repr

structure Account where
  balance : Nat
  frozen : Bool
  deriving DecidableEq, Repr

def deposit (amt : Nat) (a : Account) : Except AccountError Account :=
  if a.frozen = true then .error .frozen
  else .ok { a with balance := a.balance + amt }

def withdraw (amt : Nat) (a : Account) : Except AccountError Account :=
  if a.frozen = true then .error .frozen
  else if amt ≤ a.balance then .ok { a with balance := a.balance - amt }
  else .error .insufficientFunds

/-- Signed difference of two non-negative totals. -/
def netChange (deposits withdrawals : Nat) : Int := (deposits : Int) - (withdrawals : Int)

theorem withdraw_conserves {amt : Nat} {a a' : Account} (h : withdraw amt a = .ok a') :
    a'.balance + amt = a.balance ∧ a'.frozen = a.frozen := by
  unfold withdraw at h
  split at h
  · cases h
  · split at h
    · cases h; simp; omega
    · cases h

theorem withdraw_insufficient (amt : Nat) (a : Account) (hf : a.frozen = false)
    (hlt : a.balance < amt) : withdraw amt a = .error .insufficientFunds := by
  unfold withdraw
  simp [hf]
  omega

theorem withdraw_exact (a : Account) (hf : a.frozen = false) :
    withdraw a.balance a = .ok { a with balance := 0 } := by
  unfold withdraw
  simp [hf]

theorem frozen_blocks_withdraw (amt : Nat) (a : Account) (hf : a.frozen = true) :
    withdraw amt a = .error .frozen := by
  unfold withdraw; simp [hf]

theorem frozen_blocks_deposit (amt : Nat) (a : Account) (hf : a.frozen = true) :
    deposit amt a = .error .frozen := by
  unfold deposit; simp [hf]

theorem deposit_then_withdraw (amt : Nat) (a : Account) (hf : a.frozen = false) :
    (deposit amt a >>= withdraw amt) = .ok a := by
  obtain ⟨b, f⟩ := a
  simp only at hf
  subst hf
  simp [deposit, withdraw, bind, Except.bind]

theorem netChange_spec (d w : Nat) : netChange d w + (w : Int) = (d : Int) := by
  unfold netChange; omega

end Domain.Account
