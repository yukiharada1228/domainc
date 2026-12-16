import DomainC.Model.Spec
/-!
# Order example (P1 vertical slice)

Written with ordinary Lean types and functions. `Domain.Order.spec` is the
explicitly registered entry point.
-/
namespace Domain.Order
open DomainC

inductive OrderState where
  | draft | submitted | approved | shipped | cancelled
  deriving DecidableEq, Repr

inductive Command where
  | submit | approve | ship | cancel
  deriving DecidableEq, Repr

inductive DomainError where
  | invalidTransition
  deriving DecidableEq, Repr

def step : OrderState → Command → Except DomainError OrderState
  | .draft, .submit => .ok .submitted
  | .submitted, .approve => .ok .approved
  | .approved, .ship => .ok .shipped
  | .draft, .cancel => .ok .cancelled
  | .submitted, .cancel => .ok .cancelled
  -- Not in the plan's §5 listing (which has only 5 successes); added to meet
  -- the §13/§14 acceptance of 6 successes. See docs/adr/0009-order-approved-cancel.md.
  | .approved, .cancel => .ok .cancelled
  | _, _ => .error .invalidTransition

instance : FiniteEnum OrderState where
  all := [.draft, .submitted, .approved, .shipped, .cancelled]
  ident
    | .draft => "draft" | .submitted => "submitted" | .approved => "approved"
    | .shipped => "shipped" | .cancelled => "cancelled"
  complete := by intro a; cases a <;> decide
  nodup := by decide
  identsNodup := by decide

instance : FiniteEnum Command where
  all := [.submit, .approve, .ship, .cancel]
  ident
    | .submit => "submit" | .approve => "approve" | .ship => "ship" | .cancel => "cancel"
  complete := by intro a; cases a <;> decide
  nodup := by decide
  identsNodup := by decide

instance : FiniteEnum DomainError where
  all := [.invalidTransition]
  ident | .invalidTransition => "invalidTransition"
  complete := by intro a; cases a; decide
  nodup := by decide
  identsNodup := by decide

def machine : Machine where
  stateName := "OrderState"
  commandName := "Command"
  errorName := "DomainError"
  State := OrderState
  Command := Command
  Error := DomainError
  initial := .draft
  step := step

theorem shipped_cannot_cancel :
    step .shipped .cancel = .error .invalidTransition := by rfl

theorem cancelled_is_terminal :
    ∀ c, step .cancelled c = .error .invalidTransition := by
  intro c; cases c <;> rfl

theorem success_count : machine.successCount = 6 := by decide

theorem approved_can_cancel : step .approved .cancel = .ok .cancelled := by rfl

theorem table_size : machine.table.length = 20 := by decide

/-- Order states carry no data, so the model invariant is trivially `True`.
This is stated explicitly rather than hidden. -/
def spec : Spec where
  machine := machine
  Inv := fun _ => True
  initialInv := trivial
  preserves := fun _ _ _ _ _ => trivial

end Domain.Order
