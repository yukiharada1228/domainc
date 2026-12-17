/-! #110: pattern matching on `Option`, for translation validation. -/
namespace OptionFix

inductive Kind where | small | large
  deriving DecidableEq, Repr

structure Item where
  id : Nat
  qty : Nat
  kind : Kind
  deriving DecidableEq, Repr

def pick (a b : Item) (want : Nat) : Option Item :=
  if a.id = want then some a else if b.id = want then some b else none

/-- Match on an `Option` of a record. -/
def qtyOf (a b : Item) (want : Nat) : Nat :=
  match pick a b want with
  | none => 0
  | some it => it.qty

/-- Nested patterns: `some` with a constructor inside, and a wildcard. -/
def largeQty (o : Option Item) : Nat :=
  match o with
  | some ⟨_, q, .large⟩ => q
  | _ => 0

/-- Option of a scalar, matched inside an `Except`. -/
def need (o : Option Nat) (k : Nat) : Except Kind Nat :=
  match o with
  | none => .error .small
  | some n => if k ≤ n then .ok (n - k) else .error .large

theorem qtyOf_none (a b : Item) (w : Nat) (ha : a.id ≠ w) (hb : b.id ≠ w) : qtyOf a b w = 0 := by
  simp [qtyOf, pick, ha, hb]

end OptionFix
