import DomainC.Model.Saga
import DomainC.Model.SagaRuntime
import Inventory
import Order
/-!
# Order fulfillment saga (ADR-0067, stage 1)

When an order is submitted, reserve its stock (Inventory), then approve the
order (Order). If the reservation is refused or times out, cancel the
order. If the approval is refused (the customer cancelled meanwhile),
release the reservation.

The reservation may be accepted after the saga has given up (it timed out
while the reservation was in flight). The saga releases it then too;
`naive_misses_late_reservation` shows that `saga.compensates` fails without
that case.

The saga is a Lean specification with proofs (stage 1), and the stored saga
satisfies them however runners drive it (stage 2, `runtime_compensates`).
Nothing is generated from it yet (stage 3).
-/
namespace Domain.Fulfillment
open DomainC

/-- A command for a participant: the Inventory aggregate (one warehouse), or
the Order aggregate with the given id. -/
inductive Cmd where
  | inventory (c : Inventory.Command)
  | order (id : Nat) (c : Order.Command)
  deriving DecidableEq, Repr

inductive In where
  /-- An order was submitted (Order's `submitted`, with its line given from
  outside: Order's events carry no data). -/
  | submitted (order sku qty : Nat)
  /-- The result of a command the saga sent. -/
  | replied (c : Cmd) (ok : Bool)
  /-- The reservation took too long (time is an input, ADR-0067 §1). -/
  | timedOut
  deriving DecidableEq, Repr

inductive Phase where
  | idle | reserving | approving | completed | cancelled
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  order : Nat
  sku : Nat
  qty : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨.idle, 0, 0, 0⟩

def reserveCmd (s : State) : Cmd := .inventory (.reserve s.order s.sku s.qty)
def approveCmd (s : State) : Cmd := .order s.order .approve
def cancelCmd (s : State) : Cmd := .order s.order .cancel
def releaseCmd (s : State) : Cmd := .inventory (.release s.order)

def react (s : State) (i : In) : State × List Cmd :=
  match i with
  | .submitted o sku q =>
    match s.phase with
    | .idle => (⟨.reserving, o, sku, q⟩, [.inventory (.reserve o sku q)])
    | _ => (s, [])
  | .timedOut =>
    match s.phase with
    | .reserving => ({ s with phase := .cancelled }, [cancelCmd s])
    | _ => (s, [])
  | .replied c ok =>
    match c with
    | .inventory ic =>
      match ic with
      | .reserve _ _ _ =>
        match s.phase with
        | .reserving => if ok then ({ s with phase := .approving }, [approveCmd s]) else ({ s with phase := .cancelled }, [cancelCmd s])
        -- the reservation arrived after giving up: release it
        | .cancelled => if ok then (s, [releaseCmd s]) else (s, [])
        | _ => (s, [])
      | _ => (s, [])
    | .order _ oc =>
      match oc with
      | .approve =>
        match s.phase with
        | .approving => if ok then ({ s with phase := .completed }, []) else ({ s with phase := .cancelled }, [releaseCmd s])
        | _ => (s, [])
      | _ => (s, [])

def replyTo : In → Option (Cmd × Bool)
  | .replied c ok => some (c, ok)
  | _ => none

def compensation : Cmd → Option Cmd
  | .inventory (.reserve o _ _) => some (.inventory (.release o))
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

/-- The input that reports the result of a command (the runner builds it, ADR-0067 stage 3b). -/
def reply (c : Cmd) (ok : Bool) : In := .replied c ok

theorem replyTo_reply (c : Cmd) (ok : Bool) : replyTo (reply c ok) = some (c, ok) := rfl

def sagaOf (react : State → In → State × List Cmd) : Saga State In Cmd where
  initial := initial
  react := react
  terminal := terminal
  completed := completed
  replyTo := replyTo
  compensation := compensation

def saga : Saga State In Cmd := sagaOf react

/-! ## `saga.compensates` and `saga.terminates` -/

/-- The commands this instance can send. -/
def Form (s : State) (c : Cmd) : Prop :=
  c = reserveCmd s ∨ c = approveCmd s ∨ c = cancelCmd s ∨ c = releaseCmd s

/-- Before the outcome, the configuration is exactly known; after it, every
command is one of this instance's, and a given-up saga whose reservation was
accepted has sent the release. -/
def Inv (cfg : Saga.Config State Cmd) : Prop :=
  match cfg.state.phase with
  | .idle => cfg.outstanding = [] ∧ cfg.issued = [] ∧ cfg.accepted = []
  | .reserving => cfg.outstanding = [reserveCmd cfg.state] ∧ cfg.issued = [reserveCmd cfg.state] ∧ cfg.accepted = []
  | .approving => cfg.outstanding = [approveCmd cfg.state] ∧
      cfg.issued = [reserveCmd cfg.state, approveCmd cfg.state] ∧ cfg.accepted = [reserveCmd cfg.state]
  | .completed => (∀ c ∈ cfg.accepted, c ∈ cfg.issued) ∧ (∀ c ∈ cfg.outstanding, c ∈ cfg.issued) ∧
      ∀ c ∈ cfg.issued, Form cfg.state c
  | .cancelled => (∀ c ∈ cfg.accepted, c ∈ cfg.issued) ∧ (∀ c ∈ cfg.outstanding, c ∈ cfg.issued) ∧
      (∀ c ∈ cfg.issued, Form cfg.state c) ∧ (reserveCmd cfg.state ∈ cfg.accepted → releaseCmd cfg.state ∈ cfg.issued)

theorem inv_start : Inv saga.start := by
  simp [Inv, Saga.start, saga, sagaOf, initial]

/-- Commands from an `Inv` configuration that has decided its outcome. -/
theorem form_of_mem {s : State} {c : Cmd} (h : Form s c) {o sku q : Nat}
    (hc : c = .inventory (.reserve o sku q)) : c = reserveCmd s := by
  rcases h with h | h | h | h <;> subst hc <;> simp_all [reserveCmd, approveCmd, cancelCmd, releaseCmd]

theorem inv_feed (cfg : Saga.Config State Cmd) (i : In) (h : Inv cfg) (ha : saga.Admissible cfg i) :
    Inv (saga.feed cfg i) := by
  obtain ⟨⟨ph, o, sku, q⟩, out, iss, acc⟩ := cfg
  cases i with
  | submitted o' sku' q' =>
    cases ph <;>
      simp_all [Inv, Saga.feed, saga, sagaOf, react, replyTo, reserveCmd, approveCmd, cancelCmd, releaseCmd, Form]
  | timedOut =>
    cases ph <;>
      simp_all [Inv, Saga.feed, saga, sagaOf, react, replyTo, reserveCmd, approveCmd, cancelCmd, releaseCmd, Form]
  | replied c ok =>
    simp only [Saga.Admissible, saga, sagaOf, replyTo] at ha
    cases ph with
    | idle => simp_all [Inv]
    | reserving =>
      simp only [Inv] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.mem_singleton] at ha; subst ha
      cases ok <;> simp [Inv, Saga.feed, saga, sagaOf, react, replyTo, reserveCmd, approveCmd, cancelCmd, releaseCmd, Form]
    | approving =>
      simp only [Inv] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.mem_singleton] at ha; subst ha
      cases ok <;> simp [Inv, Saga.feed, saga, sagaOf, react, replyTo, reserveCmd, approveCmd, cancelCmd, releaseCmd, Form]
    | completed =>
      simp only [Inv] at h
      obtain ⟨hacc, hout, hform⟩ := h
      have hreact : react ⟨.completed, o, sku, q⟩ (.replied c ok) = (⟨.completed, o, sku, q⟩, []) := by
        cases c with
        | inventory ic => cases ic <;> simp [react]
        | order _ oc => cases oc <;> simp [react]
      simp only [Inv, Saga.feed, saga, sagaOf, replyTo, hreact, List.append_nil]
      refine ⟨?_, fun x hx => hout x (List.mem_of_mem_erase hx), hform⟩
      intro x hx
      split at hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact hacc x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact hout _ ha
      · exact hacc x hx
    | cancelled =>
      simp only [Inv] at h
      obtain ⟨hacc, hout, hform, hrel⟩ := h
      have hc := hform c (hout c ha)
      -- the late reservation, or any other result
      by_cases hlate : (∃ o' sku' q', c = .inventory (.reserve o' sku' q')) ∧ ok = true
      · obtain ⟨⟨o', sku', q', rfl⟩, rfl⟩ := hlate
        have hreact : react ⟨.cancelled, o, sku, q⟩ (.replied (.inventory (.reserve o' sku' q')) true) =
            (⟨.cancelled, o, sku, q⟩, [releaseCmd ⟨.cancelled, o, sku, q⟩]) := by simp [react]
        simp only [Inv, Saga.feed, saga, sagaOf, replyTo, hreact, if_true]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact List.mem_append_left _ (hacc x hx)
          · simp only [List.mem_singleton] at hx; subst hx; exact List.mem_append_left _ (hout _ ha)
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact List.mem_append_left _ (hout x (List.mem_of_mem_erase hx))
          · exact List.mem_append_right _ hx
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hform x hx
          · simp only [List.mem_singleton] at hx; subst hx; simp [Form]
        · intro _; exact List.mem_append_right _ (by simp)
      · have hreact : react ⟨.cancelled, o, sku, q⟩ (.replied c ok) = (⟨.cancelled, o, sku, q⟩, []) := by
          cases c with
          | inventory ic =>
            cases ic <;> simp [react]
            rename_i o' sku' q'
            cases ok
            · rfl
            · exact absurd ⟨⟨o', sku', q', rfl⟩, rfl⟩ hlate
          | order _ oc => cases oc <;> simp [react]
        simp only [Inv, Saga.feed, saga, sagaOf, replyTo, hreact, List.append_nil]
        refine ⟨?_, fun x hx => hout x (List.mem_of_mem_erase hx), hform, ?_⟩
        · intro x hx
          split at hx
          · rcases List.mem_append.1 hx with hx | hx
            · exact hacc x hx
            · simp only [List.mem_singleton] at hx; subst hx; exact hout _ ha
          · exact hacc x hx
        · intro hm
          apply hrel
          split at hm
          · rcases List.mem_append.1 hm with hm | hm
            · exact hm
            · simp only [List.mem_singleton] at hm
              exact absurd ⟨⟨o, sku, q, by rw [← hm]; rfl⟩, by assumption⟩ hlate
          · exact hm

theorem reachable_inv {cfg : Saga.Config State Cmd} (r : saga.Reachable cfg) : Inv cfg :=
  Saga.Reachable.induct saga (P := Inv) inv_start (fun cfg i _ h ha => inv_feed cfg i h ha) r

/-- `saga.compensates`: a given-up saga has sent the release of every
accepted reservation, including one accepted after giving up. -/
theorem compensates : saga.Compensates := by
  intro cfg r hterm hcomp c hc k hk
  have h := reachable_inv r
  obtain ⟨⟨ph, o, sku, q⟩, out, iss, acc⟩ := cfg
  cases ph <;> simp_all [saga, sagaOf, Inv, terminal, completed]
  obtain ⟨hacc, -, hform, hrel⟩ := h
  have hf := hform c (hacc c hc)
  rcases hf with rfl | rfl | rfl | rfl <;>
    simp_all [compensation, reserveCmd, approveCmd, cancelCmd, releaseCmd]

/-- `saga.terminates`: every reachable configuration can still reach an
outcome (time out, or have the approval accepted). -/
theorem terminates : saga.Terminates := by
  intro cfg r
  have h := reachable_inv r
  obtain ⟨⟨ph, o, sku, q⟩, out, iss, acc⟩ := cfg
  cases ph with
  | idle =>
    refine ⟨[.submitted 0 0 0, .timedOut], _,
      .cons (by simp [Saga.Admissible, saga, sagaOf, replyTo]) (.cons (by simp [Saga.Admissible, saga, sagaOf, replyTo]) (.nil _)), ?_⟩
    simp [Saga.feed, saga, sagaOf, react, replyTo, terminal]
  | reserving =>
    exact ⟨[.timedOut], _, .cons (by simp [Saga.Admissible, saga, sagaOf, replyTo]) (.nil _),
      by simp [Saga.feed, saga, sagaOf, react, replyTo, terminal]⟩
  | approving =>
    simp only [Inv] at h
    obtain ⟨rfl, -, -⟩ := h
    exact ⟨[.replied (.order o .approve) true], _,
      .cons (by simp [Saga.Admissible, saga, sagaOf, replyTo, approveCmd]) (.nil _),
      by simp [Saga.feed, saga, sagaOf, react, replyTo, terminal]⟩
  | completed => exact ⟨[], _, .nil _, by simp [saga, sagaOf, terminal]⟩
  | cancelled => exact ⟨[], _, .nil _, by simp [saga, sagaOf, terminal]⟩

/-! ## Driven by runners (ADR-0067, stage 2)

However runner processes interleave, crash and re-send, the inputs stored
for the saga are a run of stage 1; so the release is sent for every accepted
reservation of a given-up saga. This holds for any participants and any
routing of the commands to them. -/

theorem runtime_compensates {A F Pid : Type} {S C E Ev : A → Type} [DecidableEq A] [DecidableEq F] [DecidableEq Pid]
    {D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)} {route : Cmd → (a : A) × C a}
    {s : Runtime.SSys A F Pid In Ev} (r : Runtime.SReachable D saga route In.replied s) :
    saga.terminal (Runtime.cfgOf saga s.log).state = true → saga.completed (Runtime.cfgOf saga s.log).state = false →
      ∀ c ∈ (Runtime.cfgOf saga s.log).accepted, ∀ k, saga.compensation c = some k →
        k ∈ (Runtime.cfgOf saga s.log).issued :=
  Runtime.saga_compensates_stored (fun _ _ => rfl) compensates r

/-! ## `saga.compensation_accepted` (Inventory) -/

/-- Other processes may do anything to the warehouse except release or ship
this order's reservation (the saga's semantic lock: while the saga runs,
only the saga releases the reservation, and nobody ships an order that is
not approved). -/
def NotTouching (o : Nat) (c : Inventory.Command) : Prop := c ≠ .release o ∧ c ≠ .ship o

/-- The saga's compensation of a reservation is the release of that order. -/
theorem compensation_reserve (o sku q : Nat) :
    saga.compensation (.inventory (.reserve o sku q)) = some (.inventory (.release o)) := rfl

/-- `saga.compensation_accepted`: after a reservation is accepted, the
release of that order is accepted, whatever else happens in the warehouse
that respects `NotTouching`. Proved from Inventory's own `decide`. -/
theorem release_accepted (o sku q : Nat) :
    Inventory.decider.CompensationAccepted (.reserve o sku q) (.release o) (NotTouching o) := by
  apply Inventory.decider.compensationAccepted_of (fun s => ∃ r ∈ s.reservations, r.order = o)
  · intro s evs hd
    simp only [Inventory.decider, Inventory.decide] at hd
    split at hd; · simp at hd
    split at hd; · simp at hd
    split at hd; · simp at hd
    split at hd <;> simp at hd; subst hd
    exact ⟨⟨o, sku, q⟩, by simp [DataDecider.evolveAll, Inventory.decider, Inventory.evolve]⟩
  · intro s c evs ⟨r, hr, hro⟩ ⟨hnr, hns⟩ hd
    simp only [Inventory.decider] at hd
    cases c with
    | expect sku' q' =>
      simp only [Inventory.decide] at hd; split at hd <;> simp at hd; subst hd
      exact ⟨r, by simpa [DataDecider.evolveAll, Inventory.decider, Inventory.evolve] using hr, hro⟩
    | receive sku' q' =>
      simp only [Inventory.decide] at hd; split at hd <;> simp at hd; subst hd
      exact ⟨r, by simpa [DataDecider.evolveAll, Inventory.decider, Inventory.evolve] using hr, hro⟩
    | reserve o' sku' q' =>
      simp only [Inventory.decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd <;> simp at hd; subst hd
      exact ⟨r, by simp [DataDecider.evolveAll, Inventory.decider, Inventory.evolve, hr], hro⟩
    | release o' =>
      have hne : o' ≠ o := fun h => hnr (by rw [h])
      simp only [Inventory.decide] at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      exact ⟨r, by simp [DataDecider.evolveAll, Inventory.decider, Inventory.evolve, hr, hro, Ne.symm hne], hro⟩
    | ship o' =>
      have hne : o' ≠ o := fun h => hns (by rw [h])
      simp only [Inventory.decide] at hd
      split at hd; · simp at hd
      split at hd <;> simp at hd; subst hd
      exact ⟨r, by simp [DataDecider.evolveAll, Inventory.decider, Inventory.evolve, hr, hro, Ne.symm hne], hro⟩
    | adjust sku' n why =>
      simp only [Inventory.decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      exact ⟨r, by simpa [DataDecider.evolveAll, Inventory.decider, Inventory.evolve] using hr, hro⟩
  · intro s ⟨r, hr, hro⟩
    simp only [Inventory.decider, Inventory.decide]
    cases hf : Inventory.findRes s o with
    | none =>
      simp only [Inventory.findRes, List.find?_eq_none, decide_eq_true_eq] at hf
      exact absurd hro (hf r hr)
    | some r' => exact ⟨_, rfl⟩

/-! ## What `saga.compensates` catches -/

/-- The same saga without the last case of `react`: a reservation accepted
after giving up is ignored. -/
def naiveReact (s : State) (i : In) : State × List Cmd :=
  match s.phase, i with
  | .cancelled, .replied (.inventory (.reserve _ _ _)) true => (s, [])
  | _, _ => react s i

/-- Without that case, `saga.compensates` fails: submitted, timed out, and
then the reservation is accepted. The order is cancelled and the stock stays
reserved. -/
theorem naive_misses_late_reservation : ¬ (sagaOf naiveReact).Compensates := by
  intro h
  let G := sagaOf naiveReact
  have r1 := Saga.Reachable.feed (G := G) (.submitted 1 1 1) .start trivial
  have r2 := Saga.Reachable.feed (G := G) .timedOut r1 trivial
  have r3 := Saga.Reachable.feed (G := G) (.replied (.inventory (.reserve 1 1 1)) true) r2
    (by simp [Saga.Admissible, Saga.feed, Saga.start, G, sagaOf, naiveReact, react, replyTo, initial, terminal, completed])
  have := h _ r3 (by simp [Saga.feed, Saga.start, G, sagaOf, naiveReact, react, replyTo, initial, terminal, completed])
    (by simp [Saga.feed, Saga.start, G, sagaOf, naiveReact, react, replyTo, initial, terminal, completed])
    (.inventory (.reserve 1 1 1)) (by simp [Saga.feed, Saga.start, G, sagaOf, naiveReact, react, replyTo, initial, terminal, completed])
    (.inventory (.release 1)) rfl
  simp [Saga.feed, Saga.start, G, sagaOf, naiveReact, react, replyTo, initial, cancelCmd] at this

end Domain.Fulfillment
