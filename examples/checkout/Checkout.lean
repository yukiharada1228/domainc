import DomainC.Model.Saga
import DomainC.Model.SagaRuntime
import Inventory
import Payment
import Fulfillment
/-!
# Checkout saga: two commands in flight at once (ADR-0067, stage 4)

When an order is placed, reserve its stock (Inventory) and hold its amount
(Payment) at the same time. When both are accepted, the checkout is
complete. When one is refused, or the checkout times out first, it gives up
and undoes whichever of the two was accepted: the reservation is released,
the hold is cancelled. A result that arrives after giving up is undone then.

Unlike `Domain.Fulfillment`, two commands await their results at once, so
the order in which a runner sends them is visible in the traces of the
model (`testgen --runtime`).
-/
namespace Domain.Checkout
open DomainC

/-- A command for a participant: the Inventory aggregate (one warehouse), or
the Payment aggregate (one credit line). -/
inductive Cmd where
  | inventory (c : Inventory.Command)
  | payment (c : Payment.Command)
  deriving DecidableEq, Repr

inductive In where
  /-- An order was placed: its line and its amount. -/
  | placed (order sku qty amount : Nat)
  /-- The result of a command the saga sent. -/
  | replied (c : Cmd) (ok : Bool)
  /-- The checkout took too long (time is an input, ADR-0067 §1). -/
  | timedOut
  deriving DecidableEq, Repr

/-- `both`: neither result is in. `waitHold`: the reservation was accepted,
the hold is awaited. `waitReserve`: the other way round. -/
inductive Phase where
  | idle | both | waitHold | waitReserve | completed | cancelled
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  order : Nat
  sku : Nat
  qty : Nat
  amount : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨.idle, 0, 0, 0, 0⟩

def reserveCmd (s : State) : Cmd := .inventory (.reserve s.order s.sku s.qty)
def holdCmd (s : State) : Cmd := .payment (.hold s.order s.amount)
def releaseCmd (s : State) : Cmd := .inventory (.release s.order)
def cancelHoldCmd (s : State) : Cmd := .payment (.cancelHold s.order)

def react (s : State) (i : In) : State × List Cmd :=
  match i with
  | .placed o sku q a =>
    match s.phase with
    | .idle => (⟨.both, o, sku, q, a⟩, [.inventory (.reserve o sku q), .payment (.hold o a)])
    | _ => (s, [])
  | .timedOut =>
    match s.phase with
    | .both => ({ s with phase := .cancelled }, [])
    | .waitHold => ({ s with phase := .cancelled }, [releaseCmd s])
    | .waitReserve => ({ s with phase := .cancelled }, [cancelHoldCmd s])
    | _ => (s, [])
  | .replied c ok =>
    match c with
    | .inventory ic =>
      match ic with
      | .reserve _ _ _ =>
        match s.phase with
        | .both => if ok then ({ s with phase := .waitHold }, []) else ({ s with phase := .cancelled }, [])
        | .waitReserve => if ok then ({ s with phase := .completed }, []) else ({ s with phase := .cancelled }, [cancelHoldCmd s])
        -- the reservation arrived after giving up: release it
        | .cancelled => if ok then (s, [releaseCmd s]) else (s, [])
        | _ => (s, [])
      | _ => (s, [])
    | .payment pc =>
      match pc with
      | .hold _ _ =>
        match s.phase with
        | .both => if ok then ({ s with phase := .waitReserve }, []) else ({ s with phase := .cancelled }, [])
        | .waitHold => if ok then ({ s with phase := .completed }, []) else ({ s with phase := .cancelled }, [releaseCmd s])
        -- the hold arrived after giving up: cancel it
        | .cancelled => if ok then (s, [cancelHoldCmd s]) else (s, [])
        | _ => (s, [])
      | _ => (s, [])

def replyTo : In → Option (Cmd × Bool)
  | .replied c ok => some (c, ok)
  | _ => none

def compensation : Cmd → Option Cmd
  | .inventory (.reserve o _ _) => some (.inventory (.release o))
  | .payment (.hold o _) => some (.payment (.cancelHold o))
  | _ => none

/-- The outcome is decided: completed, or given up. -/
def terminal (s : State) : Bool :=
  match s.phase with
  | .completed => true
  | .cancelled => true
  | _ => false

def completed (s : State) : Bool :=
  match s.phase with
  | .completed => true
  | _ => false

/-- The input that reports the result of a command (the runner builds it). -/
def reply (c : Cmd) (ok : Bool) : In := .replied c ok

theorem replyTo_reply (c : Cmd) (ok : Bool) : replyTo (reply c ok) = some (c, ok) := rfl

def saga : Saga State In Cmd where
  initial := initial
  react := react
  terminal := terminal
  completed := completed
  replyTo := replyTo
  compensation := compensation

/-! ## `saga.compensates` and `saga.terminates` -/

/-- The commands this instance can send. -/
def Form (s : State) (c : Cmd) : Prop :=
  c = reserveCmd s ∨ c = holdCmd s ∨ c = releaseCmd s ∨ c = cancelHoldCmd s

/-- What a result sends after giving up. -/
def lateComp (s : State) : Cmd → Bool → List Cmd
  | .inventory (.reserve _ _ _), true => [releaseCmd s]
  | .payment (.hold _ _), true => [cancelHoldCmd s]
  | _, _ => []

theorem react_cancelled (s : State) (h : s.phase = .cancelled) (c : Cmd) (ok : Bool) :
    react s (.replied c ok) = (s, lateComp s c ok) := by
  cases c with
  | inventory ic => cases ic <;> cases ok <;> simp [react, lateComp, h]
  | payment pc => cases pc <;> cases ok <;> simp [react, lateComp, h]

theorem react_completed (s : State) (h : s.phase = .completed) (c : Cmd) (ok : Bool) :
    react s (.replied c ok) = (s, []) := by
  cases c with
  | inventory ic => cases ic <;> simp [react, h]
  | payment pc => cases pc <;> simp [react, h]

/-- After the outcome, every command is one of this instance's, and a
given-up saga has undone each of the two that was accepted. -/
def Settled (cfg : Saga.Config State Cmd) : Prop :=
  (∀ c ∈ cfg.accepted, c ∈ cfg.issued) ∧ (∀ c ∈ cfg.outstanding, c ∈ cfg.issued) ∧
    ∀ c ∈ cfg.issued, Form cfg.state c

/-- Before the outcome, the configuration is exactly known. -/
def Inv (cfg : Saga.Config State Cmd) : Prop :=
  match cfg.state.phase with
  | .idle => cfg.outstanding = [] ∧ cfg.issued = [] ∧ cfg.accepted = []
  | .both => cfg.outstanding = [reserveCmd cfg.state, holdCmd cfg.state] ∧
      cfg.issued = [reserveCmd cfg.state, holdCmd cfg.state] ∧ cfg.accepted = []
  | .waitHold => cfg.outstanding = [holdCmd cfg.state] ∧
      cfg.issued = [reserveCmd cfg.state, holdCmd cfg.state] ∧ cfg.accepted = [reserveCmd cfg.state]
  | .waitReserve => cfg.outstanding = [reserveCmd cfg.state] ∧
      cfg.issued = [reserveCmd cfg.state, holdCmd cfg.state] ∧ cfg.accepted = [holdCmd cfg.state]
  | .completed => Settled cfg
  | .cancelled => Settled cfg ∧ (reserveCmd cfg.state ∈ cfg.accepted → releaseCmd cfg.state ∈ cfg.issued) ∧
      (holdCmd cfg.state ∈ cfg.accepted → cancelHoldCmd cfg.state ∈ cfg.issued)

theorem inv_start : Inv saga.start := by
  simp [Inv, Saga.start, saga, initial]

/-- A result in a settled configuration keeps it settled. -/
theorem settled_reply {cfg : Saga.Config State Cmd} {c : Cmd} {ok : Bool} {extra : List Cmd}
    (h : Settled cfg) (hc : c ∈ cfg.outstanding) (hx : ∀ x ∈ extra, Form cfg.state x) :
    Settled ⟨cfg.state, cfg.outstanding.erase c ++ extra, cfg.issued ++ extra,
      if ok then cfg.accepted ++ [c] else cfg.accepted⟩ := by
  obtain ⟨hacc, hout, hform⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx'
    apply List.mem_append_left
    split at hx'
    · rcases List.mem_append.1 hx' with hx' | hx'
      · exact hacc x hx'
      · simp only [List.mem_singleton] at hx'; subst hx'; exact hout _ hc
    · exact hacc x hx'
  · intro x hx'
    rcases List.mem_append.1 hx' with hx' | hx'
    · exact List.mem_append_left _ (hout x (List.mem_of_mem_erase hx'))
    · exact List.mem_append_right _ hx'
  · intro x hx'
    rcases List.mem_append.1 hx' with hx' | hx'
    · exact hform x hx'
    · exact hx x hx'

theorem inv_feed (cfg : Saga.Config State Cmd) (i : In) (h : Inv cfg) (ha : saga.Admissible cfg i) :
    Inv (saga.feed cfg i) := by
  obtain ⟨⟨ph, o, sku, q, a⟩, out, iss, acc⟩ := cfg
  cases i with
  | placed o' sku' q' a' =>
    cases ph <;>
      simp_all [Inv, Settled, Saga.feed, saga, react, replyTo, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]
  | timedOut =>
    cases ph with
    | idle => simp_all [Inv, Saga.feed, saga, react, replyTo]
    | both =>
      simp only [Inv] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Inv, Settled, Saga.feed, saga, react, replyTo, Form, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]
    | waitHold =>
      simp only [Inv] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Inv, Settled, Saga.feed, saga, react, replyTo, Form, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]
    | waitReserve =>
      simp only [Inv] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Inv, Settled, Saga.feed, saga, react, replyTo, Form, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]
    | completed => simp_all [Inv, Saga.feed, saga, react, replyTo]
    | cancelled => simp_all [Inv, Saga.feed, saga, react, replyTo]
  | replied c ok =>
    simp only [Saga.Admissible, saga, replyTo] at ha
    cases ph with
    | idle => simp_all [Inv]
    | both =>
      simp only [Inv] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> cases ok <;>
        simp [Inv, Settled, Saga.feed, saga, react, replyTo, Form, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]
    | waitHold =>
      simp only [Inv] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.mem_singleton] at ha; subst ha
      cases ok <;> simp [Inv, Settled, Saga.feed, saga, react, replyTo, Form, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]
    | waitReserve =>
      simp only [Inv] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.mem_singleton] at ha; subst ha
      cases ok <;> simp [Inv, Settled, Saga.feed, saga, react, replyTo, Form, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]
    | completed =>
      simp only [Inv] at h
      have hr := react_completed ⟨.completed, o, sku, q, a⟩ rfl c ok
      simp only [Inv, Saga.feed, saga, replyTo, hr, List.append_nil]
      have := settled_reply (ok := ok) (extra := []) h ha (by simp)
      simpa using this
    | cancelled =>
      simp only [Inv] at h
      obtain ⟨hs, hrel, hcancel⟩ := h
      have hr := react_cancelled ⟨.cancelled, o, sku, q, a⟩ rfl c ok
      simp only [Inv, Saga.feed, saga, replyTo, hr]
      have hform : Form ⟨.cancelled, o, sku, q, a⟩ c := hs.2.2 c (hs.2.1 c ha)
      have hx : ∀ x ∈ lateComp ⟨.cancelled, o, sku, q, a⟩ c ok, Form ⟨.cancelled, o, sku, q, a⟩ x := by
        intro x hx
        rcases hform with rfl | rfl | rfl | rfl <;> cases ok <;>
          simp_all [lateComp, Form, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]
      refine ⟨settled_reply hs ha hx, ?_, ?_⟩
      · intro hm
        split at hm
        · rcases List.mem_append.1 hm with hm | hm
          · exact List.mem_append_left _ (hrel hm)
          · simp only [List.mem_singleton] at hm
            subst hm
            apply List.mem_append_right
            rename_i hok
            simp [hok, lateComp, reserveCmd]
        · exact List.mem_append_left _ (hrel hm)
      · intro hm
        split at hm
        · rcases List.mem_append.1 hm with hm | hm
          · exact List.mem_append_left _ (hcancel hm)
          · simp only [List.mem_singleton] at hm
            subst hm
            apply List.mem_append_right
            rename_i hok
            simp [hok, lateComp, holdCmd]
        · exact List.mem_append_left _ (hcancel hm)

theorem reachable_inv {cfg : Saga.Config State Cmd} (r : saga.Reachable cfg) : Inv cfg :=
  Saga.Reachable.induct saga (P := Inv) inv_start (fun cfg i _ h ha => inv_feed cfg i h ha) r

/-- `saga.compensates`: a given-up checkout has released the accepted
reservation and cancelled the accepted hold, including those accepted after
giving up. -/
theorem compensates : saga.Compensates := by
  intro cfg r hterm hcomp c hc k hk
  have h := reachable_inv r
  obtain ⟨⟨ph, o, sku, q, a⟩, out, iss, acc⟩ := cfg
  cases ph <;> simp_all [saga, Inv, terminal, completed]
  obtain ⟨⟨hacc, -, hform⟩, hrel, hcancel⟩ := h
  rcases hform c (hacc c hc) with rfl | rfl | rfl | rfl <;>
    simp_all [compensation, reserveCmd, holdCmd, releaseCmd, cancelHoldCmd]

/-- `saga.terminates`: every reachable configuration can still reach an
outcome (time out). -/
theorem terminates : saga.Terminates := by
  intro cfg _
  obtain ⟨⟨ph, o, sku, q, a⟩, out, iss, acc⟩ := cfg
  cases ph with
  | idle =>
    refine ⟨[.placed 0 0 0 0, .timedOut], _,
      .cons (by simp [Saga.Admissible, saga, replyTo]) (.cons (by simp [Saga.Admissible, saga, replyTo]) (.nil _)), ?_⟩
    simp [Saga.feed, saga, react, replyTo, terminal]
  | both | waitHold | waitReserve =>
    exact ⟨[.timedOut], _, .cons (by simp [Saga.Admissible, saga, replyTo]) (.nil _),
      by simp [Saga.feed, saga, react, replyTo, terminal]⟩
  | completed => exact ⟨[], _, .nil _, by simp [saga, terminal]⟩
  | cancelled => exact ⟨[], _, .nil _, by simp [saga, terminal]⟩

/-! ## Driven by runners (ADR-0067, stage 2) -/

theorem runtime_compensates {A F Pid : Type} {S C E Ev : A → Type} [DecidableEq A] [DecidableEq F] [DecidableEq Pid]
    {D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)} {route : Cmd → (a : A) × C a}
    {s : Runtime.SSys A F Pid In Ev} (r : Runtime.SReachable D saga route In.replied s) :
    saga.terminal (Runtime.cfgOf saga s.log).state = true → saga.completed (Runtime.cfgOf saga s.log).state = false →
      ∀ c ∈ (Runtime.cfgOf saga s.log).accepted, ∀ k, saga.compensation c = some k →
        k ∈ (Runtime.cfgOf saga s.log).issued :=
  Runtime.saga_compensates_stored (fun _ _ => rfl) compensates r

/-! ## `saga.compensation_accepted` -/

/-- The compensation of a reservation is the release of that order, and that
of a hold is the cancellation of that order's hold. -/
theorem compensation_reserve (o sku q : Nat) :
    saga.compensation (.inventory (.reserve o sku q)) = some (.inventory (.release o)) := rfl

theorem compensation_hold (o a : Nat) :
    saga.compensation (.payment (.hold o a)) = some (.payment (.cancelHold o)) := rfl

/-- The release is accepted after the reservation, whatever else happens in
the warehouse that respects `Fulfillment.NotTouching` (the same participant
and the same proof as the fulfillment saga). -/
theorem release_accepted (o sku q : Nat) :
    Inventory.decider.CompensationAccepted (.reserve o sku q) (.release o) (Fulfillment.NotTouching o) :=
  Fulfillment.release_accepted o sku q

/-- Other processes may do anything to the credit line except cancel or
capture this order's hold. -/
def NotSettling (o : Nat) (c : Payment.Command) : Prop := c ≠ .cancelHold o ∧ c ≠ .capture o

/-- `saga.compensation_accepted` for Payment: after a hold is accepted, the
cancellation of that order's hold is accepted, whatever else respects `NotSettling`.
Proved from Payment's own `decide`. -/
theorem cancelHold_accepted (o a : Nat) :
    Payment.decider.CompensationAccepted (.hold o a) (.cancelHold o) (NotSettling o) := by
  apply Payment.decider.compensationAccepted_of (fun s => ∃ h ∈ s.holds, h.order = o)
  · intro s evs hd
    simp only [Payment.decider, Payment.decide] at hd
    split at hd; · simp at hd
    split at hd; · simp at hd
    split at hd <;> simp at hd; subst hd
    exact ⟨⟨o, a⟩, by simp [DataDecider.evolveAll, Payment.decider, Payment.evolve]⟩
  · intro s c evs ⟨h, hh, hho⟩ ⟨hnv, hnc⟩ hd
    simp only [Payment.decider] at hd
    cases c with
    | hold o' a' =>
      simp only [Payment.decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd <;> simp at hd; subst hd
      exact ⟨h, by simp [DataDecider.evolveAll, Payment.decider, Payment.evolve, hh], hho⟩
    | cancelHold o' =>
      have hne : o' ≠ o := fun e => hnv (by rw [e])
      simp only [Payment.decide] at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      exact ⟨h, by simp [DataDecider.evolveAll, Payment.decider, Payment.evolve, hh, hho, Ne.symm hne], hho⟩
    | capture o' =>
      have hne : o' ≠ o := fun e => hnc (by rw [e])
      simp only [Payment.decide] at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      exact ⟨h, by simp [DataDecider.evolveAll, Payment.decider, Payment.evolve, hh, hho, Ne.symm hne], hho⟩
  · intro s ⟨h, hh, hho⟩
    simp only [Payment.decider, Payment.decide]
    cases hf : Payment.findHold s o with
    | none =>
      simp only [Payment.findHold, List.find?_eq_none, decide_eq_true_eq] at hf
      exact absurd hho (hf h hh)
    | some h' => exact ⟨_, rfl⟩

end Domain.Checkout
