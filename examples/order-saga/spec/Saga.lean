import DomainC.Model.DataDecider
/-!
# Order saga (orchestrator as a Decider, ADR-0065)

One stream per order. The orchestrator coordinates three participants that
own their own data (inventory, payment, shipping):

  start → reserve stock → charge → ship → completed
                │           │
                │           └ declined → release stock (compensation) → compensated
                └ rejected → failed

Commands are the participants' replies (and `start`); events record what the
saga learned (facts) and what it asks a participant to do (requests). A relay
reads the stream and sends each request with `outgoing` (the event store is
the outbox). Delivery is at least once: a reply delivered again is accepted
with no events, so it sends nothing twice.

What is proved is the orchestrator's decisions; whether the participants do
what they are asked, and whether messages arrive, is outside the proofs.
-/
namespace Saga
open DomainC

inductive Phase where
  | idle | reserving | charging | shipping | completed | failed | releasing | compensated
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  qty : Nat
  amount : Nat
  deriving DecidableEq, Repr

inductive Command where
  | start (qty amount : Nat)
  | stockReserved
  | stockRejected
  | paymentSucceeded
  | paymentFailed
  | stockReleased
  | shipped
  deriving DecidableEq, Repr

inductive Event where
  -- facts
  | started (qty amount : Nat)
  | reservationConfirmed
  | reservationRejected
  | paymentConfirmed
  | paymentDeclined
  | releaseConfirmed
  | shipmentConfirmed
  -- requests to participants (sent by the relay, see `outgoing`)
  | reserveRequested (qty : Nat)
  | chargeRequested (amount : Nat)
  | releaseRequested (qty : Nat)
  | shipRequested (qty : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | badOrder | alreadyStarted | unexpectedReply | conflictingReply
  deriving DecidableEq, Repr

def initial : State := { phase := .idle, qty := 0, amount := 0 }

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .start qty amount =>
    match s.phase with
    | .idle =>
      if qty = 0 then .error .badOrder
      else if amount = 0 then .error .badOrder
      else .ok [.started qty amount, .reserveRequested qty]
    | _ => .error .alreadyStarted
  | .stockReserved =>
    match s.phase with
    | .reserving => .ok [.reservationConfirmed, .chargeRequested s.amount]
    | .idle => .error .unexpectedReply
    | .failed => .error .conflictingReply
    | _ => .ok []
  | .stockRejected =>
    match s.phase with
    | .reserving => .ok [.reservationRejected]
    | .failed => .ok []
    | .idle => .error .unexpectedReply
    | _ => .error .conflictingReply
  | .paymentSucceeded =>
    match s.phase with
    | .charging => .ok [.paymentConfirmed, .shipRequested s.qty]
    | .shipping => .ok []
    | .completed => .ok []
    | .releasing => .error .conflictingReply
    | .compensated => .error .conflictingReply
    | _ => .error .unexpectedReply
  | .paymentFailed =>
    match s.phase with
    | .charging => .ok [.paymentDeclined, .releaseRequested s.qty]
    | .releasing => .ok []
    | .compensated => .ok []
    | .shipping => .error .conflictingReply
    | .completed => .error .conflictingReply
    | _ => .error .unexpectedReply
  | .stockReleased =>
    match s.phase with
    | .releasing => .ok [.releaseConfirmed]
    | .compensated => .ok []
    | _ => .error .unexpectedReply
  | .shipped =>
    match s.phase with
    | .shipping => .ok [.shipmentConfirmed]
    | .completed => .ok []
    | _ => .error .unexpectedReply

def evolve (s : State) (e : Event) : State :=
  match e with
  | .started qty amount => { phase := .reserving, qty := qty, amount := amount }
  | .reservationConfirmed => { s with phase := .charging }
  | .reservationRejected => { s with phase := .failed }
  | .paymentConfirmed => { s with phase := .shipping }
  | .paymentDeclined => { s with phase := .releasing }
  | .releaseConfirmed => { s with phase := .compensated }
  | .shipmentConfirmed => { s with phase := .completed }
  | _ => s

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

/-! ## Requests to participants -/

/-- A command the saga sends to a participant. -/
inductive Outgoing where
  | reserveStock (qty : Nat)
  | charge (amount : Nat)
  | releaseStock (qty : Nat)
  | ship (qty : Nat)
  deriving DecidableEq, Repr

/-- The relay's mapping: the request an event asks for, if any. -/
def outgoing (e : Event) : Option Outgoing :=
  match e with
  | .reserveRequested qty => some (.reserveStock qty)
  | .chargeRequested amount => some (.charge amount)
  | .releaseRequested qty => some (.releaseStock qty)
  | .shipRequested qty => some (.ship qty)
  | _ => none

/-- Everything the relay sends for a history, in order. -/
def sent (h : List Event) : List Outgoing := h.filterMap outgoing

/-! ## The tally: how often each fact and request occurs in a history -/

structure Tally where
  reserveReq : Nat
  reserved : Nat
  rejected : Nat
  chargeReq : Nat
  paid : Nat
  declined : Nat
  releaseReq : Nat
  released : Nat
  shipReq : Nat
  shipped : Nat
  deriving DecidableEq, Repr

def Tally.zero : Tally := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Tally.add (t : Tally) (e : Event) : Tally :=
  match e with
  | .reserveRequested _ => { t with reserveReq := t.reserveReq + 1 }
  | .reservationConfirmed => { t with reserved := t.reserved + 1 }
  | .reservationRejected => { t with rejected := t.rejected + 1 }
  | .chargeRequested _ => { t with chargeReq := t.chargeReq + 1 }
  | .paymentConfirmed => { t with paid := t.paid + 1 }
  | .paymentDeclined => { t with declined := t.declined + 1 }
  | .releaseRequested _ => { t with releaseReq := t.releaseReq + 1 }
  | .releaseConfirmed => { t with released := t.released + 1 }
  | .shipRequested _ => { t with shipReq := t.shipReq + 1 }
  | .shipmentConfirmed => { t with shipped := t.shipped + 1 }
  | .started _ _ => t

/-- The tally is a Projection of the history (a fold, like a Read Model). -/
def tallyP : DataDecider.Projection Event Tally := ⟨Tally.zero, Tally.add⟩

def tally (h : List Event) : Tally := tallyP.run h

/-- The tally each phase must have: what a history ending in that phase has
asked for and learned, exactly. -/
def profile (p : Phase) : Tally :=
  match p with
  | .idle => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .reserving => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .failed => ⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | .charging => ⟨1, 1, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | .shipping => ⟨1, 1, 0, 1, 1, 0, 0, 0, 1, 0⟩
  | .completed => ⟨1, 1, 0, 1, 1, 0, 0, 0, 1, 1⟩
  | .releasing => ⟨1, 1, 0, 1, 0, 1, 1, 0, 0, 0⟩
  | .compensated => ⟨1, 1, 0, 1, 0, 1, 1, 1, 0, 0⟩

/-- The requests a history ending in state `s` has sent, exactly and in order. -/
def plan (s : State) : List Outgoing :=
  match s.phase with
  | .idle => []
  | .reserving => [.reserveStock s.qty]
  | .failed => [.reserveStock s.qty]
  | .charging => [.reserveStock s.qty, .charge s.amount]
  | .shipping => [.reserveStock s.qty, .charge s.amount, .ship s.qty]
  | .completed => [.reserveStock s.qty, .charge s.amount, .ship s.qty]
  | .releasing => [.reserveStock s.qty, .charge s.amount, .releaseStock s.qty]
  | .compensated => [.reserveStock s.qty, .charge s.amount, .releaseStock s.qty]

/-! ## Invariant over valid histories -/

/-- What every valid history satisfies: the tally is the phase's profile, only
the empty history is idle, the order is well formed once started, and the
requests sent are the phase's plan. -/
def HistInv (h : List Event) : Prop :=
  tally h = profile (replay h).phase ∧
  ((replay h).phase = .idle → h = []) ∧
  ((replay h).phase ≠ .idle → 0 < (replay h).qty ∧ 0 < (replay h).amount) ∧
  sent h = plan (replay h)

theorem tally_append (h₁ h₂ : List Event) : tally (h₁ ++ h₂) = h₂.foldl Tally.add (tally h₁) :=
  tallyP.run_append h₁ h₂

theorem replay_append' (h₁ h₂ : List Event) : replay (h₁ ++ h₂) = h₂.foldl evolve (replay h₁) := by
  simp [replay, List.foldl_append]

theorem sent_append (h₁ h₂ : List Event) : sent (h₁ ++ h₂) = sent h₁ ++ sent h₂ := by
  simp [sent, List.filterMap_append]

/-- One decision keeps the invariant. The proof is by cases on the command
and the phase; every case is computed. -/
theorem step_hist {h : List Event} (c : Command) (evs : List Event) (hi : HistInv h)
    (hd : decide (replay h) c = .ok evs) : HistInv (h ++ evs) := by
  obtain ⟨ht, he, hq, hp⟩ := hi
  unfold HistInv
  rw [tally_append, replay_append', sent_append, hp]
  generalize hs : replay h = s at ht he hq hp hd
  obtain ⟨ph, qty, amt⟩ := s
  simp only at ht he hq hd
  cases c <;> cases ph <;> simp only [decide] at hd <;>
    (try split at hd) <;> (try split at hd) <;> simp at hd <;> subst hd <;>
    simp_all [List.foldl, evolve, Tally.add, profile, plan, sent, outgoing, Nat.pos_iff_ne_zero]

theorem hist_inv {h : List Event} (hv : decider.Valid h) : HistInv h := by
  induction hv with
  | nil => simp [HistInv, tally, tallyP, DataDecider.Projection.run, replay, initial, profile, Tally.zero, plan, sent]
  | snoc c evs _ hd ih => exact step_hist c evs ih hd

/-- The state invariant (for `step_preserves` / `replay_safe`). -/
def Inv (s : State) : Prop := s.phase ≠ .idle → 0 < s.qty ∧ 0 < s.amount

theorem step_preserves : ∀ s c t, Inv s → decider.step s c = .ok t → Inv t :=
  decider.step_preserves_of Inv fun s c evs hs hd => by
    obtain ⟨ph, qty, amt⟩ := s
    simp only [decider] at hd
    unfold Inv at hs ⊢
    simp only at hs
    cases c <;> cases ph <;> simp only [decide] at hd <;>
      (try split at hd) <;> (try split at hd) <;> simp at hd <;> subst hd <;>
      simp_all [DataDecider.evolveAll, List.foldl, decider, evolve, Nat.pos_iff_ne_zero]

theorem replay_safe {h : List Event} (hv : decider.Valid h) : Inv (replay h) :=
  (hist_inv hv).2.2.1

/-! ## What the saga guarantees -/

/-- The requests sent are exactly the plan of the current phase: each at most
once, in the order reserve → charge → ship or release. -/
theorem sent_is_plan {h : List Event} (hv : decider.Valid h) : sent h = plan (replay h) :=
  (hist_inv hv).2.2.2

/-- No request is sent twice. -/
theorem requests_unique {h : List Event} (hv : decider.Valid h) : (sent h).Nodup := by
  rw [sent_is_plan hv]
  have hq := replay_safe hv
  generalize replay h = s at hq
  obtain ⟨ph, qty, amt⟩ := s
  unfold Inv at hq
  cases ph <;> simp [plan]

/-- The compensation releases exactly the quantity that was reserved. -/
theorem release_matches_reservation {h : List Event} (hv : decider.Valid h) {q r : Nat}
    (hrel : Outgoing.releaseStock q ∈ sent h) (hres : Outgoing.reserveStock r ∈ sent h) : q = r := by
  rw [sent_is_plan hv] at hrel hres
  generalize replay h = s at hrel hres
  obtain ⟨ph, qty, amt⟩ := s
  cases ph <;> simp_all [plan]

/-- Stock is released only after the payment was declined (and the stock had
been reserved): a compensation never undoes a step that did not happen. -/
theorem release_only_after_decline {h : List Event} (hv : decider.Valid h) {q : Nat}
    (hrel : Outgoing.releaseStock q ∈ sent h) : (tally h).declined = 1 ∧ (tally h).reserved = 1 := by
  rw [sent_is_plan hv] at hrel
  rw [(hist_inv hv).1]
  generalize replay h = s at hrel
  obtain ⟨ph, qty, amt⟩ := s
  cases ph <;> simp_all [plan, profile]

/-- The goods are shipped only after the payment succeeded. -/
theorem ship_only_after_payment {h : List Event} (hv : decider.Valid h) {q : Nat}
    (hship : Outgoing.ship q ∈ sent h) : (tally h).paid = 1 ∧ (tally h).declined = 0 := by
  rw [sent_is_plan hv] at hship
  rw [(hist_inv hv).1]
  generalize replay h = s at hship
  obtain ⟨ph, qty, amt⟩ := s
  cases ph <;> simp_all [plan, profile]

/-- The customer is charged only after the stock was reserved. -/
theorem charge_only_after_reservation {h : List Event} (hv : decider.Valid h) {a : Nat}
    (hc : Outgoing.charge a ∈ sent h) : (tally h).reserved = 1 := by
  rw [sent_is_plan hv] at hc
  rw [(hist_inv hv).1]
  generalize replay h = s at hc
  obtain ⟨ph, qty, amt⟩ := s
  cases ph <;> simp_all [plan, profile]

/-- An order is never both shipped and compensated. -/
theorem ship_or_release {h : List Event} (hv : decider.Valid h) {q r : Nat} :
    ¬ (Outgoing.ship q ∈ sent h ∧ Outgoing.releaseStock r ∈ sent h) := by
  rw [sent_is_plan hv]
  generalize replay h = s
  obtain ⟨ph, qty, amt⟩ := s
  cases ph <;> simp [plan]

/-- The saga has ended: shipped, rejected at reservation, or compensated. -/
def finished (p : Phase) : Bool :=
  match p with
  | .completed => true
  | .failed => true
  | .compensated => true
  | _ => false

/-- When the saga has ended, nothing is left half done: every reserved unit
was shipped or released, and money was taken exactly when goods were shipped. -/
theorem finished_settled {h : List Event} (hv : decider.Valid h) (hf : finished (replay h).phase = true) :
    (tally h).reserved = (tally h).released + (tally h).shipped ∧ (tally h).paid = (tally h).shipped := by
  rw [(hist_inv hv).1]
  generalize replay h = s at hf
  obtain ⟨ph, qty, amt⟩ := s
  cases ph <;> simp_all [finished, profile]

/-- Once ended, the saga decides nothing more (and so sends nothing more). -/
theorem finished_frozen (s : State) (c : Command) (evs : List Event)
    (hf : finished s.phase = true) (hd : decide s c = .ok evs) : evs = [] := by
  obtain ⟨ph, qty, amt⟩ := s
  cases c <;> cases ph <;> simp_all [finished, decide]

/-- A participant's reply (every command but `start`). -/
def isReply (c : Command) : Bool :=
  match c with
  | .start _ _ => false
  | _ => true

/-- At-least-once delivery: a reply delivered again, right after it was
accepted, is accepted with no events, so nothing is sent twice. -/
theorem redelivery_emits_nothing (s : State) (c : Command) (evs : List Event)
    (hr : isReply c = true) (hd : decide s c = .ok evs) : decide (decider.evolveAll s evs) c = .ok [] := by
  obtain ⟨ph, qty, amt⟩ := s
  cases c <;> cases ph <;> simp only [isReply, decide] at hr hd <;> simp at hr hd <;> subst hd <;>
    simp [DataDecider.evolveAll, decider, evolve, decide]

/-- Every phase that has started and not ended is waiting for a reply that
moves it on (the saga never gets stuck by its own rules). -/
theorem progress (s : State) (hs : s.phase ≠ .idle) (hf : finished s.phase = false) :
    ∃ c evs, decide s c = .ok evs ∧ evs ≠ [] := by
  obtain ⟨ph, qty, amt⟩ := s
  cases ph <;> simp_all [finished]
  · exact ⟨.stockReserved, _, rfl, by simp⟩
  · exact ⟨.paymentSucceeded, _, rfl, by simp⟩
  · exact ⟨.shipped, _, rfl, by simp⟩
  · exact ⟨.stockReleased, _, rfl, by simp⟩

/-! ## Abstraction for the abstract state graph -/

def absState (s : State) : Phase := s.phase

/-- Bool view of the state invariant (restricts sampled states). -/
def isValid (s : State) : Bool :=
  match s.phase with
  | .idle => true
  | _ => Decidable.decide (0 < s.qty) && Decidable.decide (0 < s.amount)

theorem replay_isValid {h : List Event} (hv : decider.Valid h) : isValid (replay h) = true := by
  have hq := replay_safe hv
  generalize replay h = s at hq
  obtain ⟨ph, qty, amt⟩ := s
  unfold Inv at hq
  cases ph <;> simp_all [isValid]

end Saga
