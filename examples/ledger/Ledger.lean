/-!
# Ledger example (D20: lists and structural folds)

Pure functions over `List Nat` lowered to IR `foldl` (structural recursion
only, so evaluation is total). Proofs about them are by induction.
-/
namespace Domain.Ledger

def total (amounts : List Nat) : Nat := amounts.foldl (fun acc x => acc + x) 0

def count (amounts : List Nat) : Nat := amounts.length

def net (deposits withdrawals : List Nat) : Int := (total deposits : Int) - (total withdrawals : Int)

/-- Apply withdrawals in order to a balance (Nat subtraction saturates at 0). -/
def applyAll (withdrawals : List Nat) (balance : Nat) : Nat :=
  withdrawals.foldl (fun b w => b - w) balance

theorem foldl_add_shift (xs : List Nat) (a : Nat) :
    xs.foldl (fun acc x => acc + x) a = a + xs.foldl (fun acc x => acc + x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih (a + x), ih (0 + x)]; omega

theorem total_cons (x : Nat) (xs : List Nat) : total (x :: xs) = x + total xs := by
  unfold total; simp only [List.foldl_cons]; rw [foldl_add_shift]; omega

theorem total_append (xs ys : List Nat) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total_cons, ih]; omega

theorem count_spec (xs : List Nat) : count xs = xs.length := rfl

theorem applyAll_le (ws : List Nat) (b : Nat) : applyAll ws b ≤ b := by
  induction ws generalizing b with
  | nil => simp [applyAll]
  | cons w ws ih =>
    unfold applyAll at *; simp only [List.foldl_cons]
    exact Nat.le_trans (ih (b - w)) (Nat.sub_le b w)

theorem net_spec (ds ws : List Nat) : net ds ws + (total ws : Int) = (total ds : Int) := by
  unfold net; omega

end Domain.Ledger
