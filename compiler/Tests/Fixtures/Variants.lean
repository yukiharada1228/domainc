/-! #82: variants (constructors with data) and pattern matching, for
translation validation. -/
namespace VariantFix

inductive Plan where | basic | pro
  deriving DecidableEq, Repr

inductive Ev where
  | charged (amount : Nat) (plan : Plan)
  | refunded (amount : Nat)
  | cancelled
  deriving DecidableEq, Repr

structure Acc where
  paid : Nat
  refunded : Nat
  isOpen : Bool
  deriving DecidableEq, Repr

def apply (a : Acc) (e : Ev) : Acc :=
  match e with
  | .charged x _ => { a with paid := a.paid + x }
  | .refunded x => { a with refunded := a.refunded + x }
  | .cancelled => { a with isOpen := false }

def emit (a : Acc) (refund : Bool) : Ev :=
  if refund then .refunded (a.paid - a.refunded) else if a.isOpen then .cancelled else .charged 0 .basic

def proRevenue (es : List Ev) : Nat :=
  es.foldl (fun t e => match e with | .charged x .pro => t + x | _ => t) 0

/-- A cancelled account is closed. -/
theorem apply_cancelled (a : Acc) : (apply a .cancelled).isOpen = false := rfl

/-- Refunds never change the amount paid. -/
theorem apply_refund_paid (a : Acc) (x : Nat) : (apply a (.refunded x)).paid = a.paid := rfl

end VariantFix
