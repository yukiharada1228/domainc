import DomainC.Model.Spec
import DomainC.Model.Decider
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

/-! ## Event-sourced form (ES Epic E02)

The same domain as a Decider: rules only choose events, `evolve` alone
changes state. `decider_step_eq` proves it equivalent to `step` above, so the
P1 safety results carry over. -/

inductive Event where
  | submitted | approved | shipped | cancelled
  deriving DecidableEq, Repr

instance : FiniteEnum Event where
  all := [.submitted, .approved, .shipped, .cancelled]
  ident | .submitted => "submitted" | .approved => "approved" | .shipped => "shipped" | .cancelled => "cancelled"
  complete := by intro a; cases a <;> decide
  nodup := by decide
  identsNodup := by decide

def evolve : OrderState → Event → OrderState
  | _, .submitted => .submitted
  | _, .approved => .approved
  | _, .shipped => .shipped
  | _, .cancelled => .cancelled

def deciderRules : List (DRule OrderState Command Command DomainError Event) := [
  { id := "O1.submit", src := .draft, kind := .submit, outcome := .emit [.submitted] },
  { id := "O2.approve", src := .submitted, kind := .approve, outcome := .emit [.approved] },
  { id := "O3.ship", src := .approved, kind := .ship, outcome := .emit [.shipped] },
  { id := "O4.cancelDraft", src := .draft, kind := .cancel, outcome := .emit [.cancelled] },
  { id := "O5.cancelSubmitted", src := .submitted, kind := .cancel, outcome := .emit [.cancelled] },
  { id := "O6.cancelApproved", src := .approved, kind := .cancel, outcome := .emit [.cancelled] } ]

def decider : DeciderSystem where
  stateName := "OrderState"
  commandName := "Command"
  errorName := "DomainError"
  eventName := "OrderEvent"
  State := OrderState
  Command := Command
  Kind := Command
  Error := DomainError
  Event := Event
  kindOf := id
  initial := .draft
  noRule := .invalidTransition
  evolve := evolve
  rules := deciderRules

theorem decider_exclusive : decider.toRuleSystem.Exclusive :=
  decider.toRuleSystem.exclusive_of_B (by decide)

/-- The Decider and the P1 `step` agree on every (state, command). -/
theorem decider_step_eq (s : OrderState) (c : Command) : decider.step s c = step s c := by
  cases s <;> cases c <;> rfl

/-- The Decider law in the form of the ES Epic: `step` is the fold of the
decided events. -/
theorem step_is_fold (s : OrderState) (c : Command) :
    step s c = (decider.decideEvents s c).map (decider.evolveAll s) := by
  rw [← decider_step_eq]; exact decider.step_eq_fold s c

theorem decider_shipped_cannot_cancel : decider.decideEvents .shipped .cancel = .error .invalidTransition := rfl

/-- Cancelled is terminal for the Decider as well. -/
theorem decider_cancelled_terminal (c : Command) :
    decider.decideEvents .cancelled c = .error .invalidTransition := by
  cases c <;> rfl

/-- Example of replay: submit, approve, ship. -/
theorem replay_example : decider.replay [.submitted, .approved, .shipped] = .shipped := rfl

/-- Replay safety for the trivial invariant (no data). Stated generically
through `DeciderSystem.replay_safe`. -/
theorem replay_valid_safe {h : List Event} (hv : decider.Valid h) : (fun _ => True) (decider.replay h) :=
  decider.replay_safe (fun _ => True) trivial (fun _ _ _ _ _ => trivial) hv

/-- Spec of the event-sourced form; generated as `order_es.*`. -/
def esMachine : Machine := decider.toMachine decider_exclusive

theorem esMachine_step_eq (s : OrderState) (c : Command) : esMachine.step s c = step s c := by
  show decider.step s c = step s c
  exact decider_step_eq s c

def esSpec : Spec where
  machine := esMachine
  Inv := fun _ => True
  initialInv := trivial
  preserves := fun _ _ _ _ _ => trivial

end Domain.Order
