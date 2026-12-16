import DomainC.Model.Rules
import DomainC.Model.Spec
/-!
# Expense example (P3, Rule DSL)

Expense claims need two approvals (manager, then director), can be sent back
for correction (差戻し) by either approver, and are paid by finance.
Authority is an explicit input: commands carry the acting role (plan §5.2).
Everything — `step`, the relation, events, the table, TypeScript and the
diagram — is derived from the single rule list `rules` below.
-/
namespace Domain.Expense
open DomainC

inductive Role where | employee | manager | director | finance
  deriving DecidableEq, Repr

inductive State where | draft | submitted | managerApproved | approved | returned | paid
  deriving DecidableEq, Repr

inductive Command where
  | submit | resubmit
  | approve (by_ : Role) | sendBack (by_ : Role) | pay (by_ : Role)
  deriving DecidableEq, Repr

inductive Kind where | submit | resubmit | approve | sendBack | pay
  deriving DecidableEq, Repr

inductive Error where | invalidTransition | unauthorized
  deriving DecidableEq, Repr

inductive Event where | submitted | managerApproved | directorApproved | sentBack | resubmitted | paid
  deriving DecidableEq, Repr

def roles : List Role := [.employee, .manager, .director, .finance]

instance : FiniteEnum State where
  all := [.draft, .submitted, .managerApproved, .approved, .returned, .paid]
  ident | .draft => "draft" | .submitted => "submitted" | .managerApproved => "managerApproved"
        | .approved => "approved" | .returned => "returned" | .paid => "paid"
  complete := by intro a; cases a <;> decide
  nodup := by decide
  identsNodup := by decide

instance : FiniteEnum Command where
  all := [.submit, .resubmit] ++ roles.map .approve ++ roles.map .sendBack ++ roles.map .pay
  -- Identifiers must be string literals (they are extracted by kernel
  -- reduction, ADR-0016/0017).
  ident
    | .submit => "submit" | .resubmit => "resubmit"
    | .approve .employee => "approveByEmployee" | .approve .manager => "approveByManager"
    | .approve .director => "approveByDirector" | .approve .finance => "approveByFinance"
    | .sendBack .employee => "sendBackByEmployee" | .sendBack .manager => "sendBackByManager"
    | .sendBack .director => "sendBackByDirector" | .sendBack .finance => "sendBackByFinance"
    | .pay .employee => "payByEmployee" | .pay .manager => "payByManager"
    | .pay .director => "payByDirector" | .pay .finance => "payByFinance"
  complete := by intro a; cases a <;> (try rename_i r; cases r) <;> decide
  nodup := by decide
  identsNodup := by decide

instance : FiniteEnum Error where
  all := [.invalidTransition, .unauthorized]
  ident | .invalidTransition => "invalidTransition" | .unauthorized => "unauthorized"
  complete := by intro a; cases a <;> decide
  nodup := by decide
  identsNodup := by decide

instance : FiniteEnum Event where
  all := [.submitted, .managerApproved, .directorApproved, .sentBack, .resubmitted, .paid]
  ident | .submitted => "submitted" | .managerApproved => "managerApproved"
        | .directorApproved => "directorApproved" | .sentBack => "sentBack"
        | .resubmitted => "resubmitted" | .paid => "paid"
  complete := by intro a; cases a <;> decide
  nodup := by decide
  identsNodup := by decide

def Command.kind : Command → Kind
  | .submit => .submit | .resubmit => .resubmit | .approve _ => .approve
  | .sendBack _ => .sendBack | .pay _ => .pay

def Command.actor : Command → Option Role
  | .approve r | .sendBack r | .pay r => some r
  | _ => none

def actorIs (r : Role) (c : Command) : Bool := c.actor == some r
def actorIsNot (r : Role) (c : Command) : Bool := c.actor != some r

/-- The single source of truth. Allow and deny rules for the same
(state, kind) have complementary guards, so at most one rule applies. -/
def rules : List (Rule State Command Kind Error Event) := [
  { id := "E1.submit", src := .draft, kind := .submit, outcome := .allow .submitted [.submitted] },
  { id := "E2.managerApprove", src := .submitted, kind := .approve, guard := actorIs .manager,
    outcome := .allow .managerApproved [.managerApproved] },
  { id := "E2d.managerApproveDenied", src := .submitted, kind := .approve, guard := actorIsNot .manager,
    outcome := .deny .unauthorized },
  { id := "E3.directorApprove", src := .managerApproved, kind := .approve, guard := actorIs .director,
    outcome := .allow .approved [.directorApproved] },
  { id := "E3d.directorApproveDenied", src := .managerApproved, kind := .approve, guard := actorIsNot .director,
    outcome := .deny .unauthorized },
  { id := "E4.managerSendBack", src := .submitted, kind := .sendBack, guard := actorIs .manager,
    outcome := .allow .returned [.sentBack] },
  { id := "E4d.managerSendBackDenied", src := .submitted, kind := .sendBack, guard := actorIsNot .manager,
    outcome := .deny .unauthorized },
  { id := "E5.directorSendBack", src := .managerApproved, kind := .sendBack, guard := actorIs .director,
    outcome := .allow .returned [.sentBack] },
  { id := "E5d.directorSendBackDenied", src := .managerApproved, kind := .sendBack, guard := actorIsNot .director,
    outcome := .deny .unauthorized },
  { id := "E6.resubmit", src := .returned, kind := .resubmit, outcome := .allow .submitted [.resubmitted] },
  { id := "E7.pay", src := .approved, kind := .pay, guard := actorIs .finance, outcome := .allow .paid [.paid] },
  { id := "E7d.payDenied", src := .approved, kind := .pay, guard := actorIsNot .finance, outcome := .deny .unauthorized } ]

def system : RuleSystem where
  stateName := "ExpenseState"
  commandName := "ExpenseCommand"
  errorName := "ExpenseError"
  eventName := "ExpenseEvent"
  State := State
  Command := Command
  Kind := Kind
  Error := Error
  Event := Event
  kindOf := Command.kind
  initial := .draft
  noRule := .invalidTransition
  rules := rules

/-! ## Obligations -/

theorem rules_exclusive : system.Exclusive := system.exclusive_of_B (by decide)

/-- The generated machine is built from `system` *together with* the proof
that its rules are exclusive (type-level link, no other system can slip in). -/
def machine : Machine := system.toMachine rules_exclusive

theorem decide_iff_rules (s : State) (c : Command) (t : State) (evs : List Event) :
    system.decide s c = .ok (t, evs) ↔ system.RelE s c t evs :=
  system.decide_iff_relE rules_exclusive s c t evs

theorem step_iff_rules (s : State) (c : Command) (t : State) :
    system.step s c = .ok t ↔ system.Rel s c t :=
  system.step_iff_rel rules_exclusive s c t

theorem only_finance_pays (r : Role) (h : r ≠ .finance) :
    system.step .approved (.pay r) = .error .unauthorized := by
  cases r <;> first | (exact absurd rfl h) | rfl

theorem finance_pays : system.decide .approved (.pay .finance) = .ok (.paid, [.paid]) := rfl

/-- Whether a step result is `ok approved` (a Bool view used for `decide`). -/
def isApproved : Except Error State → Bool
  | .ok s => decide (s = .approved)
  | .error _ => false

theorem two_approvals_needed (r : Role) : system.step .submitted (.approve r) ≠ .ok .approved := by
  intro h
  have h' := congrArg isApproved h
  cases r <;> exact absurd h' (by decide)

theorem paid_is_terminal (c : Command) : system.step .paid c = .error .invalidTransition := by
  cases c <;> (try rename_i r; cases r) <;> rfl

theorem send_back_then_resubmit :
    (system.step .managerApproved (.sendBack .director) >>= fun s => system.step s .resubmit) = .ok .submitted := rfl

theorem table_size : machine.table.length = 84 := by decide

/-- The machine's step is the rule system's step (so the theorems above,
stated for `system`, are about what is generated). -/
theorem machine_step_eq (s : State) (c : Command) : machine.step s c = system.step s c := rfl

def spec : Spec where
  machine := machine
  Inv := fun _ => True
  initialInv := trivial
  preserves := fun _ _ _ _ _ => trivial

end Domain.Expense
