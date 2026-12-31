import DomainC.Model.Saga
import DomainC.Model.SagaRuntime
import Inventory
import Payment
import Timer
import Fulfillment
/-!
# Checkout saga: two commands in flight at once (ADR-0067, stages 4 and 5)

When an order is placed, reserve its stock (Inventory) and hold its amount
(Payment) at the same time, and book its deadline with the Timer. When both
are accepted, the checkout is complete. When one is refused, or the
checkout times out first, it gives up and undoes whichever of the two was
accepted: the reservation is released, the hold is cancelled. A result that
arrives after giving up is undone then. Once the outcome is decided
(completed or given up), the deadline is cancelled.

Unlike `Domain.Fulfillment`, two commands await their results at once, so
the order in which a runner sends them is visible in the traces of the
model (`testgen --runtime`).

Stage 5 (option B of ADR-0067 stage 4): the timeout is the Timer's `fired`
event, delivered as the fact `timedOut` (`deliver` and the user's
`translate`). The saga never reads a clock: the deadline's time comes with
`placed`, and the time of firing is an argument of the Timer's `fire`.
-/
namespace Domain.Checkout
open DomainC

/-- A command for a participant: the Inventory aggregate (one warehouse),
the Payment aggregate (one credit line), or the Timer. -/
inductive Cmd where
  | inventory (c : Inventory.Command)
  | payment (c : Payment.Command)
  | timer (c : Timer.Command)
  deriving DecidableEq, Repr

inductive In where
  /-- An order was placed: its line, its amount and its deadline (a time). -/
  | placed (order sku qty amount deadline : Nat)
  /-- The result of a command the saga sent. -/
  | replied (c : Cmd) (ok : Bool)
  /-- The deadline has passed (the Timer's `fired`, ADR-0067 §1: time is an input). -/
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
  deadline : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨.idle, 0, 0, 0, 0, 0⟩

def reserveCmd (s : State) : Cmd := .inventory (.reserve s.order s.sku s.qty)
def holdCmd (s : State) : Cmd := .payment (.hold s.order s.amount)
def scheduleCmd (s : State) : Cmd := .timer (.schedule s.order s.deadline)
def releaseCmd (s : State) : Cmd := .inventory (.release s.order)
def cancelHoldCmd (s : State) : Cmd := .payment (.cancelHold s.order)
def cancelTimerCmd (s : State) : Cmd := .timer (.cancel s.order)

def react (s : State) (i : In) : State × List Cmd :=
  match i with
  | .placed o sku q a dl =>
    match s.phase with
    | .idle => (⟨.both, o, sku, q, a, dl⟩,
        [.inventory (.reserve o sku q), .payment (.hold o a), .timer (.schedule o dl)])
    | _ => (s, [])
  | .timedOut =>
    match s.phase with
    | .both => ({ s with phase := .cancelled }, [cancelTimerCmd s])
    | .waitHold => ({ s with phase := .cancelled }, [releaseCmd s, cancelTimerCmd s])
    | .waitReserve => ({ s with phase := .cancelled }, [cancelHoldCmd s, cancelTimerCmd s])
    | _ => (s, [])
  | .replied c ok =>
    match c with
    | .inventory ic =>
      match ic with
      | .reserve _ _ _ =>
        match s.phase with
        | .both => if ok then ({ s with phase := .waitHold }, [])
            else ({ s with phase := .cancelled }, [cancelTimerCmd s])
        | .waitReserve => if ok then ({ s with phase := .completed }, [cancelTimerCmd s])
            else ({ s with phase := .cancelled }, [cancelHoldCmd s, cancelTimerCmd s])
        -- the reservation arrived after giving up: release it
        | .cancelled => if ok then (s, [releaseCmd s]) else (s, [])
        | _ => (s, [])
      | _ => (s, [])
    | .payment pc =>
      match pc with
      | .hold _ _ =>
        match s.phase with
        | .both => if ok then ({ s with phase := .waitReserve }, [])
            else ({ s with phase := .cancelled }, [cancelTimerCmd s])
        | .waitHold => if ok then ({ s with phase := .completed }, [cancelTimerCmd s])
            else ({ s with phase := .cancelled }, [releaseCmd s, cancelTimerCmd s])
        -- the hold arrived after giving up: cancel it
        | .cancelled => if ok then (s, [cancelHoldCmd s]) else (s, [])
        | _ => (s, [])
      | _ => (s, [])
    -- the Timer's results change nothing (a refused `cancel` means it fired)
    | .timer _ => (s, [])

def replyTo : In → Option (Cmd × Bool)
  | .replied c ok => some (c, ok)
  | _ => none

/-- Cancelling the deadline is not a compensation: it is sent whenever the
outcome is decided, and is refused when the timer has fired. -/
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
  c = reserveCmd s ∨ c = holdCmd s ∨ c = scheduleCmd s ∨ c = releaseCmd s ∨ c = cancelHoldCmd s ∨
    c = cancelTimerCmd s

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
  | timer tc => cases tc <;> cases ok <;> simp [react, lateComp]

theorem react_completed (s : State) (h : s.phase = .completed) (c : Cmd) (ok : Bool) :
    react s (.replied c ok) = (s, []) := by
  cases c with
  | inventory ic => cases ic <;> simp [react, h]
  | payment pc => cases pc <;> simp [react, h]
  | timer tc => cases tc <;> simp [react]

/-- Outside `idle`, an input changes only the phase. -/
theorem react_state (s : State) (i : In) (h : s.phase ≠ .idle) :
    (react s i).1 = { s with phase := (react s i).1.phase } := by
  obtain ⟨ph, o, sku, q, a, dl⟩ := s
  cases i with
  | placed => cases ph <;> simp_all [react]
  | timedOut => cases ph <;> simp_all [react]
  | replied c ok =>
    cases c with
    | inventory ic => cases ic <;> cases ph <;> cases ok <;> simp_all [react]
    | payment pc => cases pc <;> cases ph <;> cases ok <;> simp_all [react]
    | timer tc => cases tc <;> cases ph <;> simp_all [react]

/-- Every command sent is one of the instance's (in its new state). -/
theorem react_form (s : State) (i : In) : ∀ x ∈ (react s i).2, Form (react s i).1 x := by
  obtain ⟨ph, o, sku, q, a, dl⟩ := s
  cases i with
  | placed => cases ph <;> simp [react, Form, reserveCmd, holdCmd, scheduleCmd, releaseCmd, cancelHoldCmd, cancelTimerCmd]
  | timedOut => cases ph <;> simp [react, Form, reserveCmd, holdCmd, scheduleCmd, releaseCmd, cancelHoldCmd, cancelTimerCmd]
  | replied c ok =>
    cases c with
    | inventory ic => cases ic <;> cases ph <;> cases ok <;> simp [react, Form, reserveCmd, holdCmd, scheduleCmd, releaseCmd, cancelHoldCmd, cancelTimerCmd]
    | payment pc => cases pc <;> cases ph <;> cases ok <;> simp [react, Form, reserveCmd, holdCmd, scheduleCmd, releaseCmd, cancelHoldCmd, cancelTimerCmd]
    | timer tc => cases tc <;> cases ph <;> simp [react]

/-- Every command is one of this instance's; results come only for sent commands. -/
def Settled (cfg : Saga.Config State Cmd) : Prop :=
  (∀ c ∈ cfg.accepted, c ∈ cfg.issued) ∧ (∀ c ∈ cfg.outstanding, c ∈ cfg.issued) ∧
    ∀ c ∈ cfg.issued, Form cfg.state c

/-- What each phase knows: nothing sent before `placed`; a result still
awaited is not accepted; a decided outcome has cancelled the deadline, and a
given-up saga has undone each of the two that was accepted. -/
def PhaseInv (cfg : Saga.Config State Cmd) : Prop :=
  match cfg.state.phase with
  | .idle => cfg.issued = []
  | .both => reserveCmd cfg.state ∉ cfg.accepted ∧ holdCmd cfg.state ∉ cfg.accepted
  | .waitHold => holdCmd cfg.state ∉ cfg.accepted
  | .waitReserve => reserveCmd cfg.state ∉ cfg.accepted
  | .completed => cancelTimerCmd cfg.state ∈ cfg.issued
  | .cancelled => cancelTimerCmd cfg.state ∈ cfg.issued ∧
      (reserveCmd cfg.state ∈ cfg.accepted → releaseCmd cfg.state ∈ cfg.issued) ∧
      (holdCmd cfg.state ∈ cfg.accepted → cancelHoldCmd cfg.state ∈ cfg.issued)

def Inv (cfg : Saga.Config State Cmd) : Prop := Settled cfg ∧ PhaseInv cfg

theorem inv_start : Inv saga.start := by
  simp [Inv, Settled, PhaseInv, Saga.start, saga, initial]

theorem settled_feed (cfg : Saga.Config State Cmd) (i : In) (h : Inv cfg) (ha : saga.Admissible cfg i) :
    Settled (saga.feed cfg i) := by
  obtain ⟨⟨hacc, hout, hform⟩, hp⟩ := h
  have hx := react_form cfg.state i
  have hf : ∀ c ∈ cfg.issued, Form (react cfg.state i).1 c := by
    by_cases hidle : cfg.state.phase = .idle
    · intro c hc
      simp only [PhaseInv, hidle] at hp
      simp [hp] at hc
    · intro c hc
      rw [react_state _ _ hidle]
      exact hform c hc
  cases hr : replyTo i with
  | none =>
    rw [Saga.feed_none saga hr]
    refine ⟨fun c hc => List.mem_append_left _ (hacc c hc), ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (hout c hc)
      · exact List.mem_append_right _ hc
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hf c hc
      · exact hx c hc
  | some p =>
    obtain ⟨c, ok⟩ := p
    rw [Saga.feed_some saga hr]
    have hc : c ∈ cfg.outstanding := by simpa [Saga.Admissible, saga, hr] using ha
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
      · exact hf x hx'
      · exact hx x hx'

theorem phase_feed (cfg : Saga.Config State Cmd) (i : In) (h : Inv cfg) (ha : saga.Admissible cfg i) :
    PhaseInv (saga.feed cfg i) := by
  obtain ⟨⟨ph, o, sku, q, a, dl⟩, out, iss, acc⟩ := cfg
  obtain ⟨⟨hacc, hout, -⟩, hp⟩ := h
  cases i with
  | placed o' sku' q' a' dl' =>
    cases ph with
    | idle =>
      simp only [PhaseInv] at hp; subst hp
      have : acc = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc => by simpa using hacc c hc
      subst this
      simp [PhaseInv, Saga.feed, saga, react, replyTo]
    | _ => simp_all [PhaseInv, Saga.feed, saga, react, replyTo]
  | timedOut =>
    cases ph <;> simp_all [PhaseInv, Saga.feed, saga, react, replyTo, reserveCmd, holdCmd, releaseCmd,
      cancelHoldCmd, cancelTimerCmd]
  | replied c ok =>
    simp only [Saga.Admissible, saga, replyTo] at ha
    cases ph with
    | idle =>
      simp only [PhaseInv] at hp; subst hp
      exact absurd (hout c ha) (by simp)
    | completed =>
      simp only [PhaseInv] at hp
      have hr := react_completed ⟨.completed, o, sku, q, a, dl⟩ rfl c ok
      simp only [PhaseInv, Saga.feed, saga, replyTo, hr, List.append_nil]
      exact hp
    | cancelled =>
      simp only [PhaseInv] at hp
      obtain ⟨htimer, hrel, hcancel⟩ := hp
      have hr := react_cancelled ⟨.cancelled, o, sku, q, a, dl⟩ rfl c ok
      simp only [PhaseInv, Saga.feed, saga, replyTo, hr]
      refine ⟨List.mem_append_left _ htimer, ?_, ?_⟩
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
    | both | waitHold | waitReserve =>
      cases c with
      | inventory ic =>
        cases ic <;> cases ok <;> simp_all [PhaseInv, Saga.feed, saga, react, replyTo, reserveCmd, holdCmd,
          releaseCmd, cancelHoldCmd, cancelTimerCmd]
      | payment pc =>
        cases pc <;> cases ok <;> simp_all [PhaseInv, Saga.feed, saga, react, replyTo, reserveCmd, holdCmd,
          releaseCmd, cancelHoldCmd, cancelTimerCmd]
      | timer tc =>
        cases tc <;> cases ok <;> simp_all [PhaseInv, Saga.feed, saga, react, replyTo, reserveCmd, holdCmd,
          releaseCmd, cancelHoldCmd, cancelTimerCmd]

theorem inv_feed (cfg : Saga.Config State Cmd) (i : In) (h : Inv cfg) (ha : saga.Admissible cfg i) :
    Inv (saga.feed cfg i) :=
  ⟨settled_feed cfg i h ha, phase_feed cfg i h ha⟩

theorem reachable_inv {cfg : Saga.Config State Cmd} (r : saga.Reachable cfg) : Inv cfg :=
  Saga.Reachable.induct saga (P := Inv) inv_start (fun cfg i _ h ha => inv_feed cfg i h ha) r

/-- `saga.compensates`: a given-up checkout has released the accepted
reservation and cancelled the accepted hold, including those accepted after
giving up. -/
theorem compensates : saga.Compensates := by
  intro cfg r hterm hcomp c hc k hk
  obtain ⟨⟨hacc, -, hform⟩, hp⟩ := reachable_inv r
  obtain ⟨⟨ph, o, sku, q, a, dl⟩, out, iss, acc⟩ := cfg
  cases ph <;> simp_all [saga, PhaseInv, terminal, completed]
  obtain ⟨-, hrel, hcancel⟩ := hp
  rcases hform c (hacc c hc) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [compensation, reserveCmd, holdCmd, scheduleCmd, releaseCmd, cancelHoldCmd, cancelTimerCmd]

/-- `saga.terminates`: every reachable configuration can still reach an
outcome (time out). -/
theorem terminates : saga.Terminates := by
  intro cfg _
  obtain ⟨⟨ph, o, sku, q, a, dl⟩, out, iss, acc⟩ := cfg
  cases ph with
  | idle =>
    refine ⟨[.placed 0 0 0 0 0, .timedOut], _,
      .cons (by simp [Saga.Admissible, saga, replyTo]) (.cons (by simp [Saga.Admissible, saga, replyTo]) (.nil _)), ?_⟩
    simp [Saga.feed, saga, react, replyTo, terminal]
  | both | waitHold | waitReserve =>
    exact ⟨[.timedOut], _, .cons (by simp [Saga.Admissible, saga, replyTo]) (.nil _),
      by simp [Saga.feed, saga, react, replyTo, terminal]⟩
  | completed => exact ⟨[], _, .nil _, by simp [saga, terminal]⟩
  | cancelled => exact ⟨[], _, .nil _, by simp [saga, terminal]⟩

/-! ## The deadline (ADR-0067, stage 5) -/

/-- A timeout that arrives after the checkout completed (the timer fired
while the last result was being recorded) changes nothing: neither the
state nor the commands. -/
theorem timedOut_after_completed (cfg : Saga.Config State Cmd) (h : cfg.state.phase = .completed) :
    saga.feed cfg .timedOut = cfg := by
  obtain ⟨⟨ph, o, sku, q, a, dl⟩, out, iss, acc⟩ := cfg
  simp only at h; subst h
  simp [Saga.feed, saga, react, replyTo]

/-- A timeout gives up only a checkout whose outcome is not decided: when
it changes anything, the state was not terminal and the checkout is given
up. -/
theorem timedOut_gives_up_only_unsettled (s : State) (h : (saga.react s .timedOut).1 ≠ s) :
    saga.terminal s = false ∧ (saga.react s .timedOut).1.phase = .cancelled := by
  obtain ⟨ph, o, sku, q, a, dl⟩ := s
  cases ph <;> simp_all [saga, react, terminal]

/-- Once the outcome is decided (completed or given up), the deadline has
been cancelled. -/
theorem timer_cancelled {cfg : Saga.Config State Cmd} (r : saga.Reachable cfg) (h : saga.terminal cfg.state = true) :
    cancelTimerCmd cfg.state ∈ cfg.issued := by
  obtain ⟨-, hp⟩ := reachable_inv r
  obtain ⟨⟨ph, o, sku, q, a, dl⟩, out, iss, acc⟩ := cfg
  cases ph <;> simp_all [saga, PhaseInv, terminal]

/-- Cancelling the deadline is not a compensation. -/
theorem compensation_timer (c : Timer.Command) : saga.compensation (.timer c) = none := by
  cases c <;> rfl


/-- The deadline this checkout books fires at most once. -/
theorem deadline_fires_once (s : State) (h evs h' : List Timer.Event) (now now' : Nat)
    (hd : Timer.decider.decide (Timer.decider.replay h) (.fire s.order now) = .ok evs) :
    ∃ err, Timer.decider.decide (Timer.decider.replay (h ++ evs ++ h')) (.fire s.order now') = .error err :=
  Timer.fire_at_most_once h s.order now evs hd h' now'

/-- Once the cancellation this checkout sends is accepted, its deadline
does not fire. -/
theorem deadline_cancelled_no_fire (s : State) (c : Timer.Command) (hc : cancelTimerCmd s = .timer c)
    (h evs h' : List Timer.Event) (now : Nat) (hd : Timer.decider.decide (Timer.decider.replay h) c = .ok evs) :
    ∃ err, Timer.decider.decide (Timer.decider.replay (h ++ evs ++ h')) (.fire s.order now) = .error err := by
  simp only [cancelTimerCmd, Cmd.timer.injEq] at hc; subst hc
  exact Timer.fire_after_cancel h s.order evs hd h' now

/-- The deadline this checkout books does not fire before its time. -/
theorem deadline_not_early (s : State) (c : Timer.Command) (hc : scheduleCmd s = .timer c)
    (h evs h' : List Timer.Event) (now : Nat) (hd : Timer.decider.decide (Timer.decider.replay h) c = .ok evs)
    (hnow : now < s.deadline) :
    ∃ err, Timer.decider.decide (Timer.decider.replay (h ++ evs ++ h')) (.fire s.order now) = .error err := by
  simp only [scheduleCmd, Cmd.timer.injEq] at hc; subst hc
  exact Timer.fire_not_before h s.order s.deadline evs hd h' now hnow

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
