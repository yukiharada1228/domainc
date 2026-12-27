import DomainC.Model.DataDecider
/-!
# The execution rules of the generated application, as a model (ADR-0049)

`generate --arch clean` emits, around the pure functions, a fixed procedure:
load the events, replay, decide, append with an expected version; then bring
the read models up to date with a save that is conditional on the position
and the generation read (ADR-0047, ADR-0048, ADR-0059). This file states that procedure as a transition
system over one aggregate and one read model and proves what it guarantees
under arbitrary interleaving of any number of processes.

* `Sys`: the stored stream, the stored read model with its position and its
  generation (how many times it was discarded), and for every process what
  it last read (a copy of the stream, a snapshot and its generation).
* `Step`: the atomic actions. A process reads the stream, appends the events
  decided on its copy when the stream still has the length of that copy,
  reads the snapshot, or saves a snapshot advanced by the events of its copy
  when the stored position and generation are still the ones it read.
* `Inv` holds in every reachable state (`reachable_inv`): the stream is a
  valid history of the decider, and the stored read model is the projection
  of a prefix of the stream.

What this is not: a proof about the generated TypeScript or Python. Those
layers follow this procedure by construction of the generator and are
checked by scenarios; the text itself is not verified (ADR-0030). Durability,
crashes in the middle of an action, and delivery between machines are not
modelled.
-/
namespace DomainC.Runtime
open DomainC DomainC.DataDecider

variable {S C E Ev R Pid : Type}

/-- What a process holds between two actions. -/
structure Local (Ev R : Type) where
  /-- The stream as the process last read it (or as it left it by appending). -/
  known : List Ev
  /-- The read model and its position as the process last read them. -/
  snap : R × Nat
  /-- The generation the read model was in when the process read it (ADR-0059). -/
  seen : Nat := 0

/-- One aggregate: its event stream, its stored read model (with the number
of events applied to it), and the processes working on it. -/
structure Sys (Pid Ev R : Type) where
  stream : List Ev
  rm : R × Nat
  procs : Pid → Local Ev R
  /-- The generation of the stored read model (ADR-0059): how many times it
  was discarded. A save is accepted only from a snapshot of this generation. -/
  gen : Nat := 0

def upd {α : Type} [DecidableEq Pid] (f : Pid → α) (i : Pid) (v : α) : Pid → α :=
  fun j => if j = i then v else f j

/-- Nothing stored: an empty stream and the initial read model at position 0
(the stores answer "nothing" as exactly that). -/
def init (P : Projection Ev R) : Sys Pid Ev R :=
  { stream := [], rm := (P.initial, 0), procs := fun _ => { known := [], snap := (P.initial, 0) } }

/-- The snapshot a process saves: the one it read, advanced by the events of
its copy of the stream that the snapshot has not seen. -/
def advanced (P : Projection Ev R) (l : Local Ev R) : R × Nat :=
  ((l.known.drop l.snap.2).foldl P.apply l.snap.1, l.snap.2 + (l.known.drop l.snap.2).length)

/-- The atomic actions. `conflict` and `saveRefused` change nothing: they are
the two conditional writes failing. A rejected command is no action. -/
inductive Step [DecidableEq Pid] (D : DataDecider S C E Ev) (P : Projection Ev R) :
    Sys Pid Ev R → Sys Pid Ev R → Prop
  /-- Load the events of the aggregate. -/
  | readStream (s : Sys Pid Ev R) (i : Pid) :
      Step D P s { s with procs := upd s.procs i { s.procs i with known := s.stream } }
  /-- Append the events decided on the copy, the stream being at the
  expected version (the length of the copy). -/
  | append (s : Sys Pid Ev R) (i : Pid) (c : C) (evs : List Ev) :
      D.decide (D.replay (s.procs i).known) c = .ok evs →
      (s.procs i).known.length = s.stream.length →
      Step D P s { s with stream := s.stream ++ evs,
                          procs := upd s.procs i { s.procs i with known := s.stream ++ evs } }
  /-- The stream is no longer at the expected version: nothing is appended. -/
  | conflict (s : Sys Pid Ev R) (i : Pid) :
      (s.procs i).known.length ≠ s.stream.length → Step D P s s
  /-- Load the read model. -/
  | readSnap (s : Sys Pid Ev R) (i : Pid) :
      Step D P s { s with procs := upd s.procs i { s.procs i with snap := s.rm, seen := s.gen } }
  /-- Save the advanced snapshot, the stored one being at the position read
  and in the generation read. -/
  | save (s : Sys Pid Ev R) (i : Pid) :
      (s.procs i).snap.2 = s.rm.2 → (s.procs i).seen = s.gen → Step D P s { s with rm := advanced P (s.procs i) }
  /-- The stored read model moved on, or was discarded since: nothing is saved. -/
  | saveRefused (s : Sys Pid Ev R) (i : Pid) :
      ¬ ((s.procs i).snap.2 = s.rm.2 ∧ (s.procs i).seen = s.gen) → Step D P s s
  /-- A process comes to know an earlier version of the stream: its first `n`
  events, which were once the whole stream (ADR-0053: a delivered
  notification that fits the snapshot gives exactly this). -/
  | recall (s : Sys Pid Ev R) (i : Pid) (n : Nat) :
      D.Valid (s.stream.take n) →
      Step D P s { s with procs := upd s.procs i { s.procs i with known := s.stream.take n } }

/-- A read model with a position is consistent with a stream when it is the
projection of the first `position` events, and those events are themselves a
valid history (the position is where an append ended, never inside one). -/
def Consistent (D : DataDecider S C E Ev) (P : Projection Ev R) (stream : List Ev) (x : R × Nat) : Prop :=
  x.2 ≤ stream.length ∧ x.1 = P.run (stream.take x.2) ∧ D.Valid (stream.take x.2)

/-- What holds in every reachable state. -/
structure Inv (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Pid Ev R) : Prop where
  /-- The stream was produced by successive successful decisions. -/
  valid : D.Valid s.stream
  /-- Every copy of the stream is a prefix of the stream. -/
  known : ∀ i, (s.procs i).known <+: s.stream
  /-- Every copy is a valid history (it was the whole stream when read). -/
  knownValid : ∀ i, D.Valid (s.procs i).known
  /-- The stored read model is the projection of a valid prefix of the stream. -/
  rm : Consistent D P s.stream s.rm
  /-- So is every snapshot a process holds (it may be older). -/
  snap : ∀ i, Consistent D P s.stream (s.procs i).snap

theorem Consistent.append {D : DataDecider S C E Ev} {P : Projection Ev R} {stream : List Ev} {x : R × Nat}
    (h : Consistent D P stream x) (evs : List Ev) : Consistent D P (stream ++ evs) x := by
  refine ⟨by simp only [List.length_append]; exact Nat.le_trans h.1 (Nat.le_add_right _ _), ?_⟩
  rw [List.take_append_of_le_length h.1]
  exact h.2

/-- Advancing a consistent snapshot by a copy of the stream gives a
consistent snapshot. -/
theorem advanced_consistent {D : DataDecider S C E Ev} {P : Projection Ev R} {stream : List Ev} {l : Local Ev R}
    (hk : l.known <+: stream) (hkv : D.Valid l.known) (hs : Consistent D P stream l.snap) :
    Consistent D P stream (advanced P l) := by
  obtain ⟨hp, hm, hv⟩ := hs
  have hkl : l.known.length ≤ stream.length := hk.length_le
  have hkt : l.known = stream.take l.known.length := List.prefix_iff_eq_take.1 hk
  by_cases hle : l.snap.2 ≤ l.known.length
  · -- the copy is at least as long as the snapshot: the result is at the copy's length
    have hq : l.snap.2 + (l.known.drop l.snap.2).length = l.known.length := by
      simp only [List.length_drop]; omega
    refine ⟨by simp only [advanced]; omega, ?_, by simp only [advanced]; rw [hq, ← hkt]; exact hkv⟩
    simp only [advanced]
    rw [hq, ← hkt, hm]
    have htake : stream.take l.snap.2 = l.known.take l.snap.2 := by
      rw [hkt, List.take_take, Nat.min_eq_left hle]
    rw [htake]
    simp only [Projection.run]
    rw [← List.foldl_append, List.take_append_drop]
  · -- the snapshot is ahead of the copy: nothing to apply
    have hd : l.known.drop l.snap.2 = [] := List.drop_eq_nil_of_le (by omega)
    simp only [advanced, hd, List.foldl_nil, List.length_nil, Nat.add_zero]
    exact ⟨hp, hm, hv⟩

section
variable [DecidableEq Pid] {D : DataDecider S C E Ev} {P : Projection Ev R}

omit [DecidableEq Pid] in
theorem init_inv : Inv D P (init P : Sys Pid Ev R) :=
  { valid := .nil
    known := fun _ => List.prefix_refl _
    knownValid := fun _ => .nil
    rm := ⟨Nat.le_refl _, by simp [init, Projection.run], by simpa [init] using Valid.nil⟩
    snap := fun _ => ⟨Nat.le_refl _, by simp [init, Projection.run], by simpa [init] using Valid.nil⟩ }

omit [DecidableEq Pid] in
/-- An append happens only on an up-to-date copy: the events were decided on
the whole stream, not on a stale prefix. -/
theorem known_eq_stream {s : Sys Pid Ev R} (h : Inv D P s) {i : Pid}
    (hl : (s.procs i).known.length = s.stream.length) : (s.procs i).known = s.stream := by
  have := List.prefix_iff_eq_take.1 (h.known i)
  rw [this, hl, List.take_length]

/-- Every action preserves the invariant. -/
theorem Step.inv {s t : Sys Pid Ev R} (h : Inv D P s) (st : Step D P s t) : Inv D P t := by
  cases st with
  | readStream i =>
    refine { valid := h.valid, known := fun j => ?_, knownValid := fun j => ?_, rm := h.rm, snap := fun j => ?_ }
    · by_cases hj : j = i <;> simp [upd, hj, h.known]
    · by_cases hj : j = i
      · simpa [upd, hj] using h.valid
      · simpa [upd, hj] using h.knownValid j
    · by_cases hj : j = i <;> simp [upd, hj, h.snap]
  | append i c evs hdec hl =>
    have heq := known_eq_stream h hl
    have hval : D.Valid (s.stream ++ evs) := .snoc c evs h.valid (heq ▸ hdec)
    refine { valid := hval, known := fun j => ?_, knownValid := fun j => ?_,
             rm := h.rm.append evs, snap := fun j => ?_ }
    · by_cases hj : j = i
      · simp [upd, hj]
      · simp only [upd, hj, if_false]
        exact (h.known j).trans (List.prefix_append _ _)
    · by_cases hj : j = i
      · simpa [upd, hj] using hval
      · simpa [upd, hj] using h.knownValid j
    · by_cases hj : j = i
      · simpa [upd, hj] using (h.snap i).append evs
      · simpa [upd, hj] using (h.snap j).append evs
  | conflict i _ => exact h
  | readSnap i =>
    refine { valid := h.valid, known := fun j => ?_, knownValid := fun j => ?_, rm := h.rm, snap := fun j => ?_ }
    · by_cases hj : j = i <;> simp [upd, hj, h.known]
    · by_cases hj : j = i <;> simp [upd, hj, h.knownValid]
    · by_cases hj : j = i
      · simpa [upd, hj] using h.rm
      · simpa [upd, hj] using h.snap j
  | save i _ =>
    exact { valid := h.valid, known := h.known, knownValid := h.knownValid,
            rm := advanced_consistent (h.known i) (h.knownValid i) (h.snap i), snap := h.snap }
  | saveRefused i _ => exact h
  | recall i n hv =>
    refine { valid := h.valid, known := fun j => ?_, knownValid := fun j => ?_, rm := h.rm, snap := fun j => ?_ }
    · by_cases hj : j = i
      · simpa [upd, hj] using List.take_prefix n s.stream
      · simpa [upd, hj] using h.known j
    · by_cases hj : j = i
      · simpa [upd, hj] using hv
      · simpa [upd, hj] using h.knownValid j
    · by_cases hj : j = i <;> simp [upd, hj, h.snap]

/-- The states the system can be in: from nothing stored, by any actions of
any processes in any order. -/
inductive Reachable (D : DataDecider S C E Ev) (P : Projection Ev R) : Sys Pid Ev R → Prop
  | init : Reachable D P (init P)
  | step {s t : Sys Pid Ev R} : Reachable D P s → Step D P s t → Reachable D P t

theorem reachable_inv {s : Sys Pid Ev R} (r : Reachable D P s) : Inv D P s := by
  induction r with
  | init => exact init_inv
  | step _ st ih => exact Step.inv ih st

/-- The stream is append-only: no action removes or rewrites an event. -/
theorem Step.stream_prefix {s t : Sys Pid Ev R} (st : Step D P s t) : s.stream <+: t.stream := by
  cases st <;> first | exact List.prefix_refl _ | exact List.prefix_append _ _

/-- The read model never goes back: an older projection cannot overwrite a
newer one (this is what the condition on the save is for). -/
theorem Step.rm_position_mono {s t : Sys Pid Ev R} (st : Step D P s t) : s.rm.2 ≤ t.rm.2 := by
  cases st with
  | save i hp => simp only [advanced]; omega
  | _ => exact Nat.le_refl _

/-- Concurrency cannot break a business invariant: whatever the interleaving,
the write model of the stored stream satisfies every invariant that `step`
preserves (the theorems proved about the decider carry over to the store). -/
theorem reachable_safe (InvS : S → Prop) (h0 : InvS D.initial)
    (pres : ∀ s c t, InvS s → D.step s c = .ok t → InvS t)
    {s : Sys Pid Ev R} (r : Reachable D P s) : InvS (D.replay s.stream) :=
  D.replay_safe InvS h0 pres (reachable_inv r).valid

/-- A query never sees a corrupted read model: what is stored is the
projection of the first `position` events of the stream. -/
theorem read_model_is_projection {s : Sys Pid Ev R} (r : Reachable D P s) :
    s.rm.1 = P.run (s.stream.take s.rm.2) :=
  (reachable_inv r).rm.2.1

/-- The events the read model has seen are a valid history: every theorem
about the projection of valid histories holds for what a query reads, also
while the read model lags behind the stream. -/
theorem read_model_history_valid {s : Sys Pid Ev R} (r : Reachable D P s) :
    D.Valid (s.stream.take s.rm.2) :=
  (reachable_inv r).rm.2.2

/-- An accepted command was decided on the whole stored stream, never on a
stale copy: the conditional append turns a stale decision into a conflict. -/
theorem append_decided_on_stream {s : Sys Pid Ev R} (r : Reachable D P s) {i : Pid} {c : C} {evs : List Ev}
    (hdec : D.decide (D.replay (s.procs i).known) c = .ok evs)
    (hl : (s.procs i).known.length = s.stream.length) : D.decide (D.replay s.stream) c = .ok evs :=
  known_eq_stream (reachable_inv r) hl ▸ hdec

/-- At the position of the stream's end, the read model is the projection of
the whole stream. -/
theorem read_model_current {s : Sys Pid Ev R} (r : Reachable D P s)
    (hp : s.rm.2 = s.stream.length) : s.rm.1 = P.run s.stream := by
  have := read_model_is_projection r
  rwa [hp, List.take_length] at this

/-- Catching up needs only this much of the invariant: the stream is a valid
history and the stored read model is the projection of a valid prefix of it.
What the processes hold does not matter (the process reads again). -/
theorem catch_up_of {s : Sys Pid Ev R} (hv : D.Valid s.stream) (hrm : Consistent D P s.stream s.rm) (i : Pid) :
    ∃ s₁ s₂ s₃, Step D P s s₁ ∧ Step D P s₁ s₂ ∧ Step D P s₂ s₃ ∧
      s₃.stream = s.stream ∧ s₃.rm.2 = s.stream.length ∧ s₃.rm.1 = P.run s.stream := by
  let s₁ : Sys Pid Ev R := { s with procs := upd s.procs i { s.procs i with snap := s.rm, seen := s.gen } }
  let s₂ : Sys Pid Ev R := { s₁ with procs := upd s₁.procs i { s₁.procs i with known := s₁.stream } }
  have hproc : s₂.procs i = { known := s.stream, snap := s.rm, seen := s.gen } := by simp [s₂, s₁, upd]
  have hguard : (s₂.procs i).snap.2 = s₂.rm.2 := by rw [hproc]
  have hgen : (s₂.procs i).seen = s₂.gen := by rw [hproc]
  refine ⟨s₁, s₂, _, .readSnap s i, .readStream s₁ i, .save s₂ i hguard hgen, rfl, ?_, ?_⟩
  · have hle := hrm.1
    simp only [hproc, advanced, List.length_drop]
    omega
  · have hc : Consistent D P s.stream (advanced P { known := s.stream, snap := s.rm, seen := s.gen }) :=
      advanced_consistent (List.prefix_refl _) hv hrm
    have hlen : (advanced P ({ known := s.stream, snap := s.rm, seen := s.gen } : Local Ev R)).2 = s.stream.length := by
      have hle := hrm.1
      simp only [advanced, List.length_drop]
      omega
    have := hc.2.1
    rw [hlen, List.take_length] at this
    simpa [hproc] using this

/-- Catching up: a process that reads the snapshot, reads the stream and
saves, with no other action in between, leaves the read model at the end of
the stream, equal to the projection of the whole stream. The stream itself
is unchanged. Every appended event is therefore reflected in the read model
after one undisturbed catch-up, however many updates were missed before. -/
theorem catch_up {s : Sys Pid Ev R} (h : Inv D P s) (i : Pid) :
    ∃ s₁ s₂ s₃, Step D P s s₁ ∧ Step D P s₁ s₂ ∧ Step D P s₂ s₃ ∧
      s₃.stream = s.stream ∧ s₃.rm.2 = s.stream.length ∧ s₃.rm.1 = P.run s.stream :=
  catch_up_of h.valid h.rm i

end

/-! ## Faults (ADR-0051)

Two things that go wrong outside the procedure itself:

* `crash`: a process stops and starts again with nothing in hand. Whatever it
  had read is gone; whatever it had written is stored. Stopping between the
  append and the save of the read model is the case that matters: the events
  are stored and the read model has not seen them.
* `loseReadModel`: the stored read model is gone (it was discarded: the read
  model is being rebuilt). It is back to the initial model at position 0, in
  a new generation (ADR-0059): a save from a snapshot read before the loss is
  refused.

The event stream is the source of truth and is assumed durable: no fault
touches it. The actions themselves stay atomic. -/

/-- A process that has just started: no copy of the stream, no snapshot. -/
def fresh (P : Projection Ev R) : Local Ev R := { known := [], snap := (P.initial, 0) }

inductive Fault [DecidableEq Pid] (P : Projection Ev R) : Sys Pid Ev R → Sys Pid Ev R → Prop
  | crash (s : Sys Pid Ev R) (i : Pid) : Fault P s { s with procs := upd s.procs i (fresh P) }
  | loseReadModel (s : Sys Pid Ev R) : Fault P s { s with rm := (P.initial, 0), gen := s.gen + 1 }

/-- One step of the system with faults: an action of the procedure, or a fault. -/
def FStep [DecidableEq Pid] (D : DataDecider S C E Ev) (P : Projection Ev R) (s t : Sys Pid Ev R) : Prop :=
  Step D P s t ∨ Fault P s t

/-- The states the system can be in when processes may crash and the read
model may be lost, at any moment, any number of times. -/
inductive FReachable [DecidableEq Pid] (D : DataDecider S C E Ev) (P : Projection Ev R) : Sys Pid Ev R → Prop
  | init : FReachable D P (init P)
  | step {s t : Sys Pid Ev R} : FReachable D P s → FStep D P s t → FReachable D P t

section
variable [DecidableEq Pid] {D : DataDecider S C E Ev} {P : Projection Ev R}

theorem consistent_initial (stream : List Ev) : Consistent D P stream (P.initial, 0) :=
  ⟨Nat.zero_le _, by simp [Projection.run], by simpa using Valid.nil⟩

/-- A fault does not break the invariant. -/
theorem Fault.inv {s t : Sys Pid Ev R} (h : Inv D P s) (f : Fault P s t) : Inv D P t := by
  cases f with
  | crash i =>
    refine { valid := h.valid, known := fun j => ?_, knownValid := fun j => ?_, rm := h.rm, snap := fun j => ?_ }
    · by_cases hj : j = i
      · simp [upd, hj, fresh]
      · simpa [upd, hj] using h.known j
    · by_cases hj : j = i
      · simpa [upd, hj, fresh] using (Valid.nil : D.Valid [])
      · simpa [upd, hj] using h.knownValid j
    · by_cases hj : j = i
      · simpa [upd, hj, fresh] using (consistent_initial (D := D) (P := P) s.stream)
      · simpa [upd, hj] using h.snap j
  | loseReadModel =>
    exact { valid := h.valid, known := h.known, knownValid := h.knownValid,
            rm := consistent_initial s.stream, snap := h.snap }

theorem FStep.inv {s t : Sys Pid Ev R} (h : Inv D P s) (st : FStep D P s t) : Inv D P t :=
  st.elim (Step.inv h) (Fault.inv h)

/-- The invariant holds in every state reachable with faults. -/
theorem freachable_inv {s : Sys Pid Ev R} (r : FReachable D P s) : Inv D P s := by
  induction r with
  | init => exact init_inv
  | step _ st ih => exact FStep.inv ih st

theorem Reachable.withFaults {s : Sys Pid Ev R} (r : Reachable D P s) : FReachable D P s := by
  induction r with
  | init => exact .init
  | step _ st ih => exact .step ih (.inl st)

/-- No fault loses or changes a stored event. -/
theorem Fault.stream_eq {s t : Sys Pid Ev R} (f : Fault P s t) : t.stream = s.stream := by
  cases f <;> rfl

/-- With faults too, the stream only grows. -/
theorem FStep.stream_prefix {s t : Sys Pid Ev R} (st : FStep D P s t) : s.stream <+: t.stream := by
  rcases st with st | f
  · exact st.stream_prefix
  · rw [f.stream_eq]; exact List.prefix_refl _

/-- A crash leaves the stored read model where it was (only losing the read
model itself moves its position back). -/
theorem Fault.crash_rm_eq (s : Sys Pid Ev R) (i : Pid) :
    ({ s with procs := upd s.procs i (fresh P) } : Sys Pid Ev R).rm = s.rm := rfl

/-- Crashes and a lost read model cannot break a business invariant of the
stored events. -/
theorem freachable_safe (InvS : S → Prop) (h0 : InvS D.initial)
    (pres : ∀ s c t, InvS s → D.step s c = .ok t → InvS t)
    {s : Sys Pid Ev R} (r : FReachable D P s) : InvS (D.replay s.stream) :=
  D.replay_safe InvS h0 pres (freachable_inv r).valid

/-- With faults too, a query reads the projection of a valid prefix of the stream. -/
theorem freachable_read_model {s : Sys Pid Ev R} (r : FReachable D P s) :
    s.rm.1 = P.run (s.stream.take s.rm.2) ∧ D.Valid (s.stream.take s.rm.2) :=
  (freachable_inv r).rm.2

/-- Recovery: in any state reachable with faults, one undisturbed catch-up
(read the snapshot, read the stream, save) by any process makes the read
model the projection of the whole stream, and leaves the stream as it is.
After a crash between append and save, nothing appended is missing from the
read model; after the read model was lost, it is rebuilt from the events. -/
theorem recover {s : Sys Pid Ev R} (r : FReachable D P s) (i : Pid) :
    ∃ s₁ s₂ s₃, Step D P s s₁ ∧ Step D P s₁ s₂ ∧ Step D P s₂ s₃ ∧
      s₃.stream = s.stream ∧ s₃.rm.2 = s.stream.length ∧ s₃.rm.1 = P.run s.stream :=
  catch_up (freachable_inv r) i

end

/-! ## Several read models, and notifications delivered in any order (ADR-0053)

An aggregate has several read models, of different types, each with its own
position. After an append a notification (the version before, the events
appended) is in transit; a process may receive any notification in transit,
at any time, any number of times (duplication, reordering), or never (loss).

A process applies a notification to a read model only when the snapshot it
holds is at the notification's version (`receive`); the save stays
conditional on the stored position. Otherwise it reads the stream.

Every read model, looked at alone (`view`), behaves as the single read model
of the model above: all its theorems hold for each. -/

section
variable {M : Type}

/-- Update of a dependent function at one index. -/
def dupd [DecidableEq M] {α : M → Type} (f : (m : M) → α m) (m₀ : M) (v : α m₀) : (m : M) → α m :=
  fun m => if h : m = m₀ then h ▸ v else f m

theorem dupd_same [DecidableEq M] {α : M → Type} (f : (m : M) → α m) (m₀ : M) (v : α m₀) : dupd f m₀ v m₀ = v := by
  simp [dupd]

theorem dupd_ne [DecidableEq M] {α : M → Type} (f : (m : M) → α m) {m m₀ : M} (v : α m₀) (h : m ≠ m₀) :
    dupd f m₀ v m = f m := by
  simp [dupd, h]

structure MLocal (Ev : Type) (R : M → Type) where
  known : List Ev
  snap : (m : M) → R m × Nat
  /-- The generation each read model was in when the process read it. -/
  seen : M → Nat

/-- One aggregate with a read model per `m : M`, and the notifications in
transit: (version before the append, events appended). -/
structure MSys (Pid Ev : Type) (R : M → Type) where
  stream : List Ev
  rm : (m : M) → R m × Nat
  procs : Pid → MLocal Ev R
  chan : List (Nat × List Ev)
  /-- The generation of each read model (ADR-0059). -/
  gen : M → Nat

variable {R' : M → Type}

/-- The system as one read model sees it. -/
def view (m : M) (s : MSys Pid Ev R') : Sys Pid Ev (R' m) :=
  { stream := s.stream, rm := s.rm m, gen := s.gen m,
    procs := fun i => { known := (s.procs i).known, snap := (s.procs i).snap m, seen := (s.procs i).seen m } }

def minit (P : (m : M) → Projection Ev (R' m)) : MSys Pid Ev R' :=
  { stream := [], rm := fun m => ((P m).initial, 0),
    procs := fun _ => { known := [], snap := fun m => ((P m).initial, 0), seen := fun _ => 0 }, chan := [],
    gen := fun _ => 0 }

inductive MStep [DecidableEq Pid] [DecidableEq M] (D : DataDecider S C E Ev) (P : (m : M) → Projection Ev (R' m)) :
    MSys Pid Ev R' → MSys Pid Ev R' → Prop
  | readStream (s : MSys Pid Ev R') (i : Pid) :
      MStep D P s { s with procs := upd s.procs i { s.procs i with known := s.stream } }
  /-- The conditional append; a notification goes in transit. -/
  | append (s : MSys Pid Ev R') (i : Pid) (c : C) (evs : List Ev) :
      D.decide (D.replay (s.procs i).known) c = .ok evs →
      (s.procs i).known.length = s.stream.length →
      MStep D P s { s with stream := s.stream ++ evs,
                           procs := upd s.procs i { s.procs i with known := s.stream ++ evs },
                           chan := s.chan ++ [(s.stream.length, evs)] }
  | readSnap (s : MSys Pid Ev R') (i : Pid) (m : M) :
      MStep D P s { s with procs := upd s.procs i { s.procs i with snap := dupd (s.procs i).snap m (s.rm m),
                                                                    seen := upd (s.procs i).seen m (s.gen m) } }
  /-- The conditional save of one read model. -/
  | save (s : MSys Pid Ev R') (i : Pid) (m : M) :
      ((s.procs i).snap m).2 = (s.rm m).2 → (s.procs i).seen m = s.gen m →
      MStep D P s { s with rm := dupd s.rm m (advanced (P m) ⟨(s.procs i).known, (s.procs i).snap m, (s.procs i).seen m⟩) }
  /-- A notification in transit reaches a process whose snapshot of `m` is at
  the notification's version: the process now knows the stream up to the end
  of that append. The notification stays in transit (it may arrive again). -/
  | receive (s : MSys Pid Ev R') (i : Pid) (m : M) (msg : Nat × List Ev) :
      msg ∈ s.chan → ((s.procs i).snap m).2 = msg.1 →
      MStep D P s { s with procs := upd s.procs i { s.procs i with known := s.stream.take (msg.1 + msg.2.length) } }
  | crash (s : MSys Pid Ev R') (i : Pid) :
      MStep D P s { s with procs := upd s.procs i { known := [], snap := fun m => ((P m).initial, 0), seen := fun _ => 0 } }
  | loseReadModel (s : MSys Pid Ev R') (m : M) :
      MStep D P s { s with rm := dupd s.rm m ((P m).initial, 0), gen := upd s.gen m (s.gen m + 1) }
  /-- Notifications are lost. -/
  | loseMessages (s : MSys Pid Ev R') (chan : List (Nat × List Ev)) :
      chan ⊆ s.chan → MStep D P s { s with chan := chan }

inductive MReachable [DecidableEq Pid] [DecidableEq M] (D : DataDecider S C E Ev) (P : (m : M) → Projection Ev (R' m)) :
    MSys Pid Ev R' → Prop
  | init : MReachable D P (minit P)
  | step {s t : MSys Pid Ev R'} : MReachable D P s → MStep D P s t → MReachable D P t

/-- Every notification in transit is a piece of the stream at its place, and
the stream up to its end was once the whole stream. -/
def ChanInv (D : DataDecider S C E Ev) (s : MSys Pid Ev R') : Prop :=
  ∀ msg ∈ s.chan, msg.1 + msg.2.length ≤ s.stream.length ∧
    s.stream.take (msg.1 + msg.2.length) = s.stream.take msg.1 ++ msg.2 ∧
    D.Valid (s.stream.take (msg.1 + msg.2.length))

variable [DecidableEq Pid] [DecidableEq M] {D : DataDecider S C E Ev} {P : (m : M) → Projection Ev (R' m)}

/-- Seen by one read model, a step of the system is a step of the single
read model system (an action, or a fault), or changes nothing. -/
theorem MStep.view {s t : MSys Pid Ev R'} (hc : ChanInv D s) (st : MStep D P s t) (m : M) :
    view m t = view m s ∨ FStep D (P m) (view m s) (view m t) := by
  cases st with
  | readStream i =>
    refine .inr (.inl ?_)
    have key : Runtime.view m ({ s with procs := upd s.procs i { s.procs i with known := s.stream } } : MSys Pid Ev R') =
        { Runtime.view m s with procs := upd (Runtime.view m s).procs i { (Runtime.view m s).procs i with known := (Runtime.view m s).stream } } := by
      simp only [Runtime.view]; congr 1; funext j; by_cases hj : j = i <;> simp [upd, hj]
    rw [key]; exact .readStream _ i
  | append i c evs hdec hl =>
    refine .inr (.inl ?_)
    have key : Runtime.view m ({ s with stream := s.stream ++ evs, procs := upd s.procs i { s.procs i with known := s.stream ++ evs }, chan := s.chan ++ [(s.stream.length, evs)] } : MSys Pid Ev R') =
        { Runtime.view m s with stream := (Runtime.view m s).stream ++ evs, procs := upd (Runtime.view m s).procs i { (Runtime.view m s).procs i with known := (Runtime.view m s).stream ++ evs } } := by
      simp only [Runtime.view]; congr 1; funext j; by_cases hj : j = i <;> simp [upd, hj]
    rw [key]; exact .append _ i c evs hdec hl
  | readSnap i m' =>
    by_cases hm : m = m'
    · subst hm
      refine .inr (.inl ?_)
      have key : Runtime.view m ({ s with procs := upd s.procs i { s.procs i with snap := dupd (s.procs i).snap m (s.rm m), seen := upd (s.procs i).seen m (s.gen m) } } : MSys Pid Ev R') =
          { Runtime.view m s with procs := upd (Runtime.view m s).procs i { (Runtime.view m s).procs i with snap := (Runtime.view m s).rm, seen := (Runtime.view m s).gen } } := by
        simp only [Runtime.view]; congr 1; funext j; by_cases hj : j = i <;> simp [upd, hj, dupd_same]
      rw [key]; exact .readSnap _ i
    · left
      simp only [Runtime.view]; congr 1; funext j; by_cases hj : j = i <;> simp [upd, hj, hm, dupd_ne _ _ hm]
  | save i m' hp hg =>
    by_cases hm : m = m'
    · subst hm
      refine .inr (.inl ?_)
      have key : Runtime.view m ({ s with rm := dupd s.rm m (advanced (P m) ⟨(s.procs i).known, (s.procs i).snap m, (s.procs i).seen m⟩) } : MSys Pid Ev R') =
          { Runtime.view m s with rm := advanced (P m) ((Runtime.view m s).procs i) } := by
        simp only [Runtime.view, dupd_same]
      rw [key]; exact .save _ i hp hg
    · left
      simp only [Runtime.view, dupd_ne _ _ hm]
  | receive i m' msg hmem _ =>
    refine .inr (.inl ?_)
    have key : Runtime.view m ({ s with procs := upd s.procs i { s.procs i with known := s.stream.take (msg.1 + msg.2.length) } } : MSys Pid Ev R') =
        { Runtime.view m s with procs := upd (Runtime.view m s).procs i { (Runtime.view m s).procs i with known := (Runtime.view m s).stream.take (msg.1 + msg.2.length) } } := by
      simp only [Runtime.view]; congr 1; funext j; by_cases hj : j = i <;> simp [upd, hj]
    rw [key]; exact .recall _ i _ (hc msg hmem).2.2
  | crash i =>
    refine .inr (.inr ?_)
    have key : Runtime.view m ({ s with procs := upd s.procs i { known := [], snap := fun m => ((P m).initial, 0), seen := fun _ => 0 } } : MSys Pid Ev R') =
        { Runtime.view m s with procs := upd (Runtime.view m s).procs i (fresh (P m)) } := by
      simp only [Runtime.view]; congr 1; funext j; by_cases hj : j = i <;> simp [upd, hj, fresh]
    rw [key]; exact .crash _ i
  | loseReadModel m' =>
    by_cases hm : m = m'
    · subst hm
      refine .inr (.inr ?_)
      have key : Runtime.view m ({ s with rm := dupd s.rm m ((P m).initial, 0), gen := upd s.gen m (s.gen m + 1) } : MSys Pid Ev R') =
          { Runtime.view m s with rm := ((P m).initial, 0), gen := (Runtime.view m s).gen + 1 } := by
        simp [Runtime.view, dupd_same, upd]
      rw [key]; exact .loseReadModel _
    · left
      simp [Runtime.view, dupd_ne _ _ hm, upd, hm]
  | loseMessages chan _ => exact .inl rfl

/-- What holds in every reachable state of the system with several read
models: each read model's view is reachable in the single system; the
notifications are pieces of the stream; the stream is valid and every copy
is a prefix of it. -/
structure MInv (D : DataDecider S C E Ev) (P : (m : M) → Projection Ev (R' m)) (s : MSys Pid Ev R') : Prop where
  views : ∀ m, FReachable D (P m) (Runtime.view m s)
  chan : ChanInv D s
  valid : D.Valid s.stream
  known : ∀ i, (s.procs i).known <+: s.stream

theorem MStep.minv {s t : MSys Pid Ev R'} (h : MInv D P s) (st : MStep D P s t) : MInv D P t := by
  have hviews : ∀ m, FReachable D (P m) (Runtime.view m t) := fun m => by
    rcases st.view h.chan m with e | f
    · rw [e]; exact h.views m
    · exact .step (h.views m) f
  cases st with
  | readStream i =>
    exact ⟨hviews, h.chan, h.valid, fun j => by by_cases hj : j = i <;> simp [upd, hj, h.known]⟩
  | append i c evs hdec hl =>
    have heq : (s.procs i).known = s.stream := by
      have := List.prefix_iff_eq_take.1 (h.known i)
      rw [this, hl, List.take_length]
    have hval : D.Valid (s.stream ++ evs) := .snoc c evs h.valid (heq ▸ hdec)
    refine ⟨hviews, ?_, hval, fun j => ?_⟩
    · intro msg hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨hle, hseg, hv⟩ := h.chan msg hmem
        have hle1 : msg.1 ≤ s.stream.length := Nat.le_trans (Nat.le_add_right _ _) hle
        refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
        · rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle1]; exact hseg
        · rw [List.take_append_of_le_length hle]; exact hv
      · subst hmem
        have hfull : (s.stream ++ evs).take (s.stream.length + evs.length) = s.stream ++ evs := by
          rw [← List.length_append]; exact List.take_length
        refine ⟨by simp, ?_, ?_⟩
        · show (s.stream ++ evs).take (s.stream.length + evs.length) = (s.stream ++ evs).take s.stream.length ++ evs
          rw [hfull, List.take_left']
          rfl
        · show D.Valid ((s.stream ++ evs).take (s.stream.length + evs.length))
          rw [hfull]; exact hval
    · by_cases hj : j = i
      · simp [upd, hj]
      · simp only [upd, hj, if_false]
        exact (h.known j).trans (List.prefix_append _ _)
  | readSnap i m' =>
    exact ⟨hviews, h.chan, h.valid, fun j => by by_cases hj : j = i <;> simp [upd, hj, h.known]⟩
  | save i m' _ _ => exact ⟨hviews, h.chan, h.valid, h.known⟩
  | receive i m' msg _ _ =>
    refine ⟨hviews, h.chan, h.valid, fun j => ?_⟩
    by_cases hj : j = i
    · simpa [upd, hj] using List.take_prefix _ s.stream
    · simpa [upd, hj] using h.known j
  | crash i =>
    exact ⟨hviews, h.chan, h.valid, fun j => by by_cases hj : j = i <;> simp [upd, hj, h.known]⟩
  | loseReadModel m' => exact ⟨hviews, h.chan, h.valid, h.known⟩
  | loseMessages chan hsub =>
    exact ⟨hviews, fun msg hmem => h.chan msg (hsub hmem), h.valid, h.known⟩

theorem mreachable_inv {s : MSys Pid Ev R'} (r : MReachable D P s) : MInv D P s := by
  induction r with
  | init => exact ⟨fun _ => .init, fun _ hmem => by simp [minit] at hmem, .nil, fun _ => List.prefix_refl _⟩
  | step _ st ih => exact MStep.minv ih st

/-- Each read model alone is the single read model of the model above:
whatever the order, duplication and loss of notifications, crashes, and
losses of read models, everything proved there holds for it. -/
theorem mreachable_view {s : MSys Pid Ev R'} (r : MReachable D P s) (m : M) :
    FReachable D (P m) (Runtime.view m s) :=
  (mreachable_inv r).views m

/-- Every read model is the projection of a valid prefix of the stream. -/
theorem mreachable_read_model {s : MSys Pid Ev R'} (r : MReachable D P s) (m : M) :
    (s.rm m).1 = (P m).run (s.stream.take (s.rm m).2) ∧ D.Valid (s.stream.take (s.rm m).2) :=
  freachable_read_model (mreachable_view r m)

/-- Two read models never contradict each other: the one that is behind is
the projection of a prefix of the history the other one is the projection
of. At the same position they are projections of the same history. -/
theorem read_models_consistent {s : MSys Pid Ev R'} (r : MReachable D P s) (m₁ m₂ : M)
    (hle : (s.rm m₁).2 ≤ (s.rm m₂).2) :
    ∃ h₁ h₂ : List Ev, h₁ <+: h₂ ∧ D.Valid h₁ ∧ D.Valid h₂ ∧
      (s.rm m₁).1 = (P m₁).run h₁ ∧ (s.rm m₂).1 = (P m₂).run h₂ ∧ (h₁.length = h₂.length → h₁ = h₂) := by
  obtain ⟨e₁, v₁⟩ := mreachable_read_model r m₁
  obtain ⟨e₂, v₂⟩ := mreachable_read_model r m₂
  refine ⟨_, _, List.take_prefix_take_left hle, v₁, v₂, e₁, e₂, fun hlen => ?_⟩
  exact List.IsPrefix.eq_of_length (List.take_prefix_take_left hle) hlen

/-- A notification that fits the snapshot is applied as it is: the snapshot
advanced by what the process knows after `receive` is the snapshot with the
notification's events applied. -/
theorem receive_is_apply {s : MSys Pid Ev R'} (hc : ChanInv D s) {msg : Nat × List Ev} (hmem : msg ∈ s.chan)
    (m : M) (snap : R' m × Nat) (hs : snap.2 = msg.1) :
    advanced (P m) ⟨s.stream.take (msg.1 + msg.2.length), snap, 0⟩ =
      (msg.2.foldl (P m).apply snap.1, msg.1 + msg.2.length) := by
  obtain ⟨_, hseg, _⟩ := hc msg hmem
  have hlen : (s.stream.take msg.1).length = msg.1 := by
    have := congrArg List.length hseg
    simp only [List.length_append, List.length_take] at this ⊢
    omega
  have hd : (s.stream.take (msg.1 + msg.2.length)).drop snap.2 = msg.2 := by
    rw [hs, hseg]
    exact List.drop_left' hlen
  simp only [advanced, hd]
  rw [hs]

/-- Catching up one read model: read its snapshot, read the stream, save.
Undisturbed, this makes it the projection of the whole stream, whatever
notifications were lost, duplicated or reordered before. The stream and the
other read models are untouched. -/
theorem mcatch_up {s : MSys Pid Ev R'} (r : MReachable D P s) (i : Pid) (m : M) :
    ∃ s₁ s₂ s₃, MStep D P s s₁ ∧ MStep D P s₁ s₂ ∧ MStep D P s₂ s₃ ∧ s₃.stream = s.stream ∧
      (s₃.rm m).2 = s.stream.length ∧ (s₃.rm m).1 = (P m).run s.stream ∧ ∀ m', m' ≠ m → s₃.rm m' = s.rm m' := by
  have hinv := freachable_inv (mreachable_view r m)
  have hrm : Consistent D (P m) s.stream (s.rm m) := hinv.rm
  let s₁ : MSys Pid Ev R' := { s with procs := upd s.procs i { s.procs i with snap := dupd (s.procs i).snap m (s.rm m),
                                                                               seen := upd (s.procs i).seen m (s.gen m) } }
  let s₂ : MSys Pid Ev R' := { s₁ with procs := upd s₁.procs i { s₁.procs i with known := s₁.stream } }
  have hk : (s₂.procs i).known = s.stream := by simp [s₂, s₁, upd]
  have hsn : (s₂.procs i).snap m = s.rm m := by simp [s₂, s₁, upd, dupd_same]
  have hse : (s₂.procs i).seen m = s.gen m := by simp [s₂, s₁, upd]
  have hguard : ((s₂.procs i).snap m).2 = (s₂.rm m).2 := by rw [hsn]
  have hc : Consistent D (P m) s.stream (advanced (P m) ⟨s.stream, s.rm m, s.gen m⟩) :=
    advanced_consistent (l := ⟨s.stream, s.rm m, s.gen m⟩) (List.prefix_refl _) hinv.valid hrm
  have hlen : (advanced (P m) (⟨s.stream, s.rm m, s.gen m⟩ : Local Ev (R' m))).2 = s.stream.length := by
    have hle := hrm.1
    simp only [advanced, List.length_drop]
    omega
  refine ⟨s₁, s₂, _, .readSnap s i m, .readStream s₁ i, .save s₂ i m hguard hse, rfl, ?_, ?_, ?_⟩
  · simp only [dupd_same, hk, hsn, hse]; exact hlen
  · have := hc.2.1
    rw [hlen, List.take_length] at this
    simp only [dupd_same, hk, hsn, hse]; exact this
  · intro m' hne
    exact dupd_ne _ _ hne

end

/-- Several steps in a row. -/
inductive MSteps {M : Type} {R' : M → Type} [DecidableEq Pid] [DecidableEq M] (D : DataDecider S C E Ev)
    (P : (m : M) → Projection Ev (R' m)) : MSys Pid Ev R' → MSys Pid Ev R' → Prop
  | refl (s : MSys Pid Ev R') : MSteps D P s s
  | tail {s t u : MSys Pid Ev R'} : MSteps D P s t → MStep D P t u → MSteps D P s u

theorem MSteps.reachable {M : Type} {R' : M → Type} [DecidableEq Pid] [DecidableEq M] {D : DataDecider S C E Ev}
    {P : (m : M) → Projection Ev (R' m)} {s t : MSys Pid Ev R'} (r : MReachable D P s) (st : MSteps D P s t) :
    MReachable D P t := by
  induction st with
  | refl => exact r
  | tail _ st ih => exact .step ih st

/-- One round of a dispatcher (ADR-0055): a process catches up each of the
given read models in turn. Undisturbed, this leaves every one of them the
projection of the whole stream, whatever was missed before, and does not
touch the stream. -/
theorem dispatch_all {M : Type} {R' : M → Type} [DecidableEq Pid] [DecidableEq M] {D : DataDecider S C E Ev}
    {P : (m : M) → Projection Ev (R' m)} {s : MSys Pid Ev R'} (r : MReachable D P s) (i : Pid) (ms : List M) :
    ∃ t, MSteps D P s t ∧ t.stream = s.stream ∧
      ∀ m ∈ ms, (t.rm m).2 = s.stream.length ∧ (t.rm m).1 = (P m).run s.stream := by
  induction ms with
  | nil => exact ⟨s, .refl s, rfl, fun _ h => by simp at h⟩
  | cons m rest ih =>
    obtain ⟨t, hst, hstream, hrest⟩ := ih
    obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, hs₃, hpos, hmodel, hother⟩ := mcatch_up (MSteps.reachable r hst) i m
    refine ⟨t₃, .tail (.tail (.tail hst h₁) h₂) h₃, by rw [hs₃, hstream], fun m' hm' => ?_⟩
    by_cases hm : m' = m
    · subst hm
      rw [hpos, hmodel, hstream]
      exact ⟨rfl, rfl⟩
    · rw [hother m' hm]
      simp only [List.mem_cons] at hm'
      exact hrest m' (hm'.resolve_left hm)

/-- Why the position is checked before a notification is applied: applying
the same notification twice gives a read model that is the projection of no
history (here: a count of 2 for one event). -/
theorem blind_delivery_counts_twice :
    let count : Projection Unit Nat := { initial := 0, apply := fun n _ => n + 1 }
    [()].foldl count.apply ([()].foldl count.apply count.initial) ≠ count.run [()] := by
  decide

/-! ## When a write is not all-or-nothing (ADR-0054)

The model takes the conditional append and the conditional save as single
actions. This section says what that assumption is worth.

* The append: if only some of the events of one append are written, the
  stream need not be a valid history and business invariants proved for the
  decider can fail (`torn_append_breaks_invariants`). The event store must
  write the events of one append all or nothing; nothing in the procedure
  repairs a torn append.
* The read model: if the stored read model is damaged in any way (model and
  position written separately and torn, a bad migration, a bug in an
  adapter), the write side is untouched (`creachable_safe`), but catching up
  does not repair it, because the position is trusted
  (`corrupt_position_defeats_catch_up`). Discarding the read model and every
  snapshot taken from it, and catching up again, does (`scrub_recovers`).
  A read model store whose save can be torn is therefore usable, if a torn
  save is detected and answered by a rebuild. -/

/-- The part of the invariant that does not mention the read model. -/
structure StreamInv (D : DataDecider S C E Ev) (s : Sys Pid Ev R) : Prop where
  valid : D.Valid s.stream
  known : ∀ i, (s.procs i).known <+: s.stream
  knownValid : ∀ i, D.Valid (s.procs i).known

/-- The stored read model is replaced by anything at all. -/
inductive Corrupt : Sys Pid Ev R → Sys Pid Ev R → Prop
  | readModel (s : Sys Pid Ev R) (x : R × Nat) : Corrupt s { s with rm := x }

/-- A step of the system whose read model store can be damaged. -/
def CStep [DecidableEq Pid] (D : DataDecider S C E Ev) (P : Projection Ev R) (s t : Sys Pid Ev R) : Prop :=
  FStep D P s t ∨ Corrupt s t

inductive CReachable [DecidableEq Pid] (D : DataDecider S C E Ev) (P : Projection Ev R) : Sys Pid Ev R → Prop
  | init : CReachable D P (init P)
  | step {s t : Sys Pid Ev R} : CReachable D P s → CStep D P s t → CReachable D P t

/-- Discard the stored read model and every snapshot a process holds. -/
def scrub (P : Projection Ev R) (s : Sys Pid Ev R) : Sys Pid Ev R :=
  { s with rm := (P.initial, 0), procs := fun i => { known := (s.procs i).known, snap := (P.initial, 0) } }

section
variable [DecidableEq Pid] {D : DataDecider S C E Ev} {P : Projection Ev R}

theorem Step.streamInv {s t : Sys Pid Ev R} (h : StreamInv D s) (st : Step D P s t) : StreamInv D t := by
  cases st with
  | readStream i =>
    refine ⟨h.valid, fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = i <;> simp [upd, hj, h.known]
    · by_cases hj : j = i
      · simpa [upd, hj] using h.valid
      · simpa [upd, hj] using h.knownValid j
  | append i c evs hdec hl =>
    have heq : (s.procs i).known = s.stream := by
      have := List.prefix_iff_eq_take.1 (h.known i)
      rw [this, hl, List.take_length]
    have hval : D.Valid (s.stream ++ evs) := .snoc c evs h.valid (heq ▸ hdec)
    refine ⟨hval, fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = i
      · simp [upd, hj]
      · simp only [upd, hj, if_false]
        exact (h.known j).trans (List.prefix_append _ _)
    · by_cases hj : j = i
      · simpa [upd, hj] using hval
      · simpa [upd, hj] using h.knownValid j
  | conflict i _ => exact h
  | readSnap i =>
    refine ⟨h.valid, fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = i <;> simp [upd, hj, h.known]
    · by_cases hj : j = i <;> simp [upd, hj, h.knownValid]
  | save i _ => exact ⟨h.valid, h.known, h.knownValid⟩
  | saveRefused i _ => exact h
  | recall i n hv =>
    refine ⟨h.valid, fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = i
      · simpa [upd, hj] using List.take_prefix n s.stream
      · simpa [upd, hj] using h.known j
    · by_cases hj : j = i
      · simpa [upd, hj] using hv
      · simpa [upd, hj] using h.knownValid j

theorem CStep.streamInv {s t : Sys Pid Ev R} (h : StreamInv D s) (st : CStep D P s t) : StreamInv D t := by
  rcases st with (st | f) | c
  · exact st.streamInv h
  · cases f with
    | crash i =>
      refine ⟨h.valid, fun j => ?_, fun j => ?_⟩
      · by_cases hj : j = i
        · simp [upd, hj, fresh]
        · simpa [upd, hj] using h.known j
      · by_cases hj : j = i
        · simpa [upd, hj, fresh] using (Valid.nil : D.Valid [])
        · simpa [upd, hj] using h.knownValid j
    | loseReadModel => exact ⟨h.valid, h.known, h.knownValid⟩
  · cases c with
    | readModel x => exact ⟨h.valid, h.known, h.knownValid⟩

theorem creachable_streamInv {s : Sys Pid Ev R} (r : CReachable D P s) : StreamInv D s := by
  induction r with
  | init => exact ⟨.nil, fun _ => List.prefix_refl _, fun _ => .nil⟩
  | step _ st ih => exact CStep.streamInv ih st

/-- However the read model store is damaged, the write side is not: the
stored events satisfy every invariant that `step` preserves. -/
theorem creachable_safe (InvS : S → Prop) (h0 : InvS D.initial)
    (pres : ∀ s c t, InvS s → D.step s c = .ok t → InvS t)
    {s : Sys Pid Ev R} (r : CReachable D P s) : InvS (D.replay s.stream) :=
  D.replay_safe InvS h0 pres (creachable_streamInv r).valid

/-- With the read model and all snapshots discarded, the invariant holds again. -/
theorem scrub_inv {s : Sys Pid Ev R} (h : StreamInv D s) : Inv D P (scrub P s) :=
  { valid := h.valid, known := h.known, knownValid := h.knownValid,
    rm := consistent_initial s.stream, snap := fun _ => consistent_initial s.stream }

/-- Rebuild: after any damage to the read model store, discarding the read
model and the snapshots and catching up once gives the projection of the
whole stream. The stream is untouched throughout. -/
theorem scrub_recovers {s : Sys Pid Ev R} (r : CReachable D P s) (i : Pid) :
    ∃ s₁ s₂ s₃, Step D P (scrub P s) s₁ ∧ Step D P s₁ s₂ ∧ Step D P s₂ s₃ ∧
      s₃.stream = s.stream ∧ s₃.rm.2 = s.stream.length ∧ s₃.rm.1 = P.run s.stream :=
  catch_up (scrub_inv (creachable_streamInv r)) i

end

/-- A decider whose every command appends two events. -/
def pairs : DataDecider Nat Unit Unit Unit :=
  { initial := 0, decide := fun _ _ => .ok [(), ()], evolve := fun n _ => n + 1 }

theorem pairs_valid_even {h : List Unit} (hv : pairs.Valid h) : h.length % 2 = 0 := by
  induction hv with
  | nil => rfl
  | snoc c evs _ hdec ih =>
    simp only [pairs] at hdec
    injection hdec with he
    subst he
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- A torn append: the command decided two events and only the first was
written. The stream is then no valid history, and an invariant that `step`
preserves (the state is even), which every execution with atomic appends
keeps (`reachable_safe`), fails. -/
theorem torn_append_breaks_invariants :
    ¬ pairs.Valid ([] ++ ([(), ()] : List Unit).take 1) ∧
    (∀ s c t, s % 2 = 0 → pairs.step s c = .ok t → t % 2 = 0) ∧
    ¬ (pairs.replay ([] ++ ([(), ()] : List Unit).take 1) % 2 = 0) := by
  refine ⟨fun hv => ?_, fun s c t hs h => ?_, by decide⟩
  · have := pairs_valid_even hv
    simp at this
  · simp only [DataDecider.step, pairs, Except.map, DataDecider.evolveAll, List.foldl_cons, List.foldl_nil] at h
    injection h with h
    omega

/-! ## The model as a function (ADR-0050, ADR-0051)

`exec` performs one action of a numbered process, or a fault. It is the model in
executable form: the worker runs it on the IR evaluator to produce the
traces that the generated layers are compared with, and `exec_sound` ties it
to `FStep`, so every state on such a trace is `FReachable` and satisfies
`Inv`. -/

/-- What a process does. `command` is the conditional append of the events
decided on the process's copy of the stream. -/
inductive Action (C : Type) where
  | readStream (i : Nat)
  | command (i : Nat) (c : C)
  | readSnap (i : Nat)
  | save (i : Nat)
  /-- Fault: process `i` restarts with nothing in hand. -/
  | crash (i : Nat)
  /-- Fault: the stored read model is lost. -/
  | loseReadModel

inductive Outcome where
  | read | accepted | rejected | conflict | saved | refused | crashed | lost | duplicate | delivered | stale
  | dispatched | idle
  /-- ADR-0058: the stored read model was damaged; a process rebuilt it. -/
  | damaged | rebuilt
  deriving DecidableEq, Repr

def Outcome.name : Outcome → String
  | .read => "read" | .accepted => "accepted" | .rejected => "rejected"
  | .conflict => "conflict" | .saved => "saved" | .refused => "refused"
  | .crashed => "crashed" | .lost => "lost" | .duplicate => "duplicate"
  | .delivered => "delivered" | .stale => "stale"
  | .dispatched => "dispatched" | .idle => "idle"
  | .damaged => "damaged" | .rebuilt => "rebuilt"

def exec (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Nat Ev R) : Action C → Sys Nat Ev R × Outcome
  | .readStream i => ({ s with procs := upd s.procs i { s.procs i with known := s.stream } }, .read)
  | .command i c =>
    match D.decide (D.replay (s.procs i).known) c with
    | .error _ => (s, .rejected)
    | .ok evs =>
      if (s.procs i).known.length = s.stream.length then
        ({ s with stream := s.stream ++ evs,
                  procs := upd s.procs i { s.procs i with known := s.stream ++ evs } }, .accepted)
      else (s, .conflict)
  | .readSnap i => ({ s with procs := upd s.procs i { s.procs i with snap := s.rm, seen := s.gen } }, .read)
  | .save i =>
    if (s.procs i).snap.2 = s.rm.2 ∧ (s.procs i).seen = s.gen then ({ s with rm := advanced P (s.procs i) }, .saved)
    else (s, .refused)
  | .crash i => ({ s with procs := upd s.procs i (fresh P) }, .crashed)
  | .loseReadModel => ({ s with rm := (P.initial, 0), gen := s.gen + 1 }, .lost)

/-- Every action of `exec` is a step of the model (an action of the
procedure or a fault), or changes nothing. -/
theorem exec_sound (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Nat Ev R) (a : Action C) :
    (exec D P s a).1 = s ∨ FStep D P s (exec D P s a).1 := by
  cases a with
  | crash i => exact .inr (.inr (.crash s i))
  | loseReadModel => exact .inr (.inr (.loseReadModel s))
  | readStream i => exact .inr (.inl (.readStream s i))
  | command i c =>
    simp only [exec]
    cases hdec : D.decide (D.replay (s.procs i).known) c with
    | error e => exact .inl rfl
    | ok evs =>
      by_cases hl : (s.procs i).known.length = s.stream.length
      · simp only [hl, if_true]
        exact .inr (.inl (.append s i c evs hdec hl))
      · simp [hl]
  | readSnap i => exact .inr (.inl (.readSnap s i))
  | save i =>
    simp only [exec]
    by_cases hp : (s.procs i).snap.2 = s.rm.2 ∧ (s.procs i).seen = s.gen
    · rw [if_pos hp]
      exact .inr (.inl (.save s i hp.1 hp.2))
    · rw [if_neg hp]
      exact .inl rfl

def execAll (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Nat Ev R) (as : List (Action C)) : Sys Nat Ev R :=
  as.foldl (fun s a => (exec D P s a).1) s

/-- Every state on a trace of `exec` is reachable (with faults), hence
satisfies `Inv`. -/
theorem execAll_reachable (D : DataDecider S C E Ev) (P : Projection Ev R) {s : Sys Nat Ev R}
    (r : FReachable D P s) (as : List (Action C)) : FReachable D P (execAll D P s as) := by
  induction as generalizing s with
  | nil => exact r
  | cons a as ih =>
    simp only [execAll, List.foldl_cons]
    apply ih
    rcases exec_sound D P s a with h | h
    · rw [h]; exact r
    · exact .step r h

/-! ## Command ids: a re-sent command is applied at most once (ADR-0052)

After a crash the caller does not know whether its command was applied, and
sends it again. In the model so far the second copy is decided again on the
stream as it then is, and unless the domain refuses it, its events are
appended a second time (`resent_command_applies_twice`).

With a command id the store records, in the same atomic append, which id
produced which events, and refuses an id it has recorded. `ISys` adds that
record (`log`) to the system; the stream is the concatenation of the recorded
batches. Appends without an id are recorded without one and are not
protected. -/

/-- The system with the record of appends: who (which command id, if any)
appended which events, in order. -/
structure ISys (K Pid Ev R : Type) where
  sys : Sys Pid Ev R
  log : List (Option K × List Ev)

/-- The command ids recorded so far. -/
def ids {K : Type} (log : List (Option K × List Ev)) : List K := log.filterMap (·.1)

/-- The events of the recorded appends, in order. -/
def flat {K : Type} (log : List (Option K × List Ev)) : List Ev := log.flatMap (·.2)

/-- What the command with id `k` appended, if it was applied. -/
def resultOf {K : Type} [DecidableEq K] (log : List (Option K × List Ev)) (k : K) : Option (List Ev) :=
  (log.find? (fun e => e.1 = some k)).map (·.2)

/-- The system after process `i` appended `evs` (as in `Step.append`). -/
def appended [DecidableEq Pid] (s : Sys Pid Ev R) (i : Pid) (evs : List Ev) : Sys Pid Ev R :=
  { s with stream := s.stream ++ evs, procs := upd s.procs i { s.procs i with known := s.stream ++ evs } }

/-- Steps of the system with command ids. `append` is the conditional append
that also refuses a recorded id; `duplicate` is that refusal (or the check
before deciding); `plain` is every step that does not append. -/
inductive IStep {K : Type} [DecidableEq Pid] (D : DataDecider S C E Ev) (P : Projection Ev R) :
    ISys K Pid Ev R → ISys K Pid Ev R → Prop
  | plain (s : ISys K Pid Ev R) (t : Sys Pid Ev R) :
      FStep D P s.sys t → t.stream = s.sys.stream → IStep D P s ⟨t, s.log⟩
  | append (s : ISys K Pid Ev R) (i : Pid) (k : Option K) (c : C) (evs : List Ev) :
      D.decide (D.replay (s.sys.procs i).known) c = .ok evs →
      (s.sys.procs i).known.length = s.sys.stream.length →
      (∀ k', k = some k' → k' ∉ ids s.log) →
      IStep D P s ⟨appended s.sys i evs, s.log ++ [(k, evs)]⟩
  | duplicate (s : ISys K Pid Ev R) (k : K) : k ∈ ids s.log → IStep D P s s

inductive IReachable {K : Type} [DecidableEq Pid] (D : DataDecider S C E Ev) (P : Projection Ev R) :
    ISys K Pid Ev R → Prop
  | init : IReachable D P ⟨init P, []⟩
  | step {s t : ISys K Pid Ev R} : IReachable D P s → IStep D P s t → IReachable D P t

/-- The record and the stream agree, and no id is recorded twice. -/
structure IInv {K : Type} (s : ISys K Pid Ev R) : Prop where
  stream : s.sys.stream = flat s.log
  nodup : (ids s.log).Nodup

section
variable {K : Type} [DecidableEq Pid] {D : DataDecider S C E Ev} {P : Projection Ev R}

/-- A step with command ids is a step of the system without them, or changes
nothing there: everything proved for `FReachable` carries over. -/
theorem IStep.sys {s t : ISys K Pid Ev R} (st : IStep D P s t) : t.sys = s.sys ∨ FStep D P s.sys t.sys := by
  cases st with
  | plain t f _ => exact .inr f
  | append i k c evs hdec hl _ => exact .inr (.inl (.append s.sys i c evs hdec hl))
  | duplicate k _ => exact .inl rfl

theorem ireachable_freachable {s : ISys K Pid Ev R} (r : IReachable D P s) : FReachable D P s.sys := by
  induction r with
  | init => exact .init
  | step _ st ih =>
    rcases st.sys with h | h
    · rw [h]; exact ih
    · exact .step ih h

theorem IStep.iinv {s t : ISys K Pid Ev R} (h : IInv s) (st : IStep D P s t) : IInv t := by
  cases st with
  | plain t _ hs => exact ⟨by rw [hs]; exact h.stream, h.nodup⟩
  | append i k c evs _ _ hk =>
    refine ⟨by simp [appended, flat, h.stream], ?_⟩
    cases k with
    | none => simpa [ids] using h.nodup
    | some k' =>
      have hk' := hk k' rfl
      simp only [ids, List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at hk' ⊢
      exact List.nodup_append.2 ⟨h.nodup, by simp, by
        intro a ha b hb
        simp at hb
        subst hb
        intro hab
        exact hk' (hab ▸ ha)⟩
  | duplicate k _ => exact h

theorem ireachable_iinv {s : ISys K Pid Ev R} (r : IReachable D P s) : IInv s := by
  induction r with
  | init => exact ⟨rfl, by simp [ids]⟩
  | step _ st ih => exact IStep.iinv ih st

/-- At most once: however often a command is re-sent, by whichever process,
after whatever crashes, its id is recorded at most once: its events were
appended at most once. -/
theorem applied_at_most_once {s : ISys K Pid Ev R} (r : IReachable D P s) : (ids s.log).Nodup :=
  (ireachable_iinv r).nodup

/-- The stream is exactly the recorded appends, in order. -/
theorem stream_is_log {s : ISys K Pid Ev R} (r : IReachable D P s) : s.sys.stream = flat s.log :=
  (ireachable_iinv r).stream

/-- The record only grows. -/
theorem IStep.log_prefix {s t : ISys K Pid Ev R} (st : IStep D P s t) : s.log <+: t.log := by
  cases st <;> first | exact List.prefix_refl _ | exact List.prefix_append _ _

/-- The answer to a re-sent command never changes: what a command id
appended stays what it appended. -/
theorem IStep.result_stable [DecidableEq K] {s t : ISys K Pid Ev R} (st : IStep D P s t) {k : K} {evs : List Ev}
    (h : resultOf s.log k = some evs) : resultOf t.log k = some evs := by
  obtain ⟨rest, hr⟩ := st.log_prefix
  simp only [resultOf] at h ⊢
  rw [← hr, List.find?_append]
  cases hf : s.log.find? (fun e => e.1 = some k) with
  | none => simp [hf] at h
  | some e => simpa [hf] using h

/-- Business invariants hold for the stored events with command ids too. -/
theorem ireachable_safe (InvS : S → Prop) (h0 : InvS D.initial)
    (pres : ∀ s c t, InvS s → D.step s c = .ok t → InvS t)
    {s : ISys K Pid Ev R} (r : IReachable D P s) : InvS (D.replay s.sys.stream) :=
  freachable_safe InvS h0 pres (ireachable_freachable r)

end

/-! ### The model with command ids as a function -/

/-- An action with command ids: a command with an optional id, the delivery
of a notification, or any other action (`.command` there is a command without
an id). -/
inductive IAction (K C : Type) where
  | command (i : Nat) (k : Option K) (c : C)
  /-- ADR-0053: the notification of the `j`-th recorded append reaches process
  `i`. If the process's snapshot is at that append's version, the process now
  knows the stream up to the end of that append; otherwise nothing changes. -/
  | deliver (i : Nat) (j : Nat)
  | other (a : Action C)

/-- Every prefix of the record is a valid history: the stream up to the end
of any recorded append was once the whole stream. -/
def LogValid {K : Type} (D : DataDecider S C E Ev) (log : List (Option K × List Ev)) : Prop :=
  ∀ j, D.Valid (flat (log.take j))

theorem flat_take_prefix {K : Type} (log : List (Option K × List Ev)) (j : Nat) :
    flat (log.take j) <+: flat log := by
  conv => rhs; rw [← List.take_append_drop j log]
  simp only [flat, List.flatMap_append]
  exact List.prefix_append _ _

theorem ireachable_logValid {K : Type} [DecidableEq Pid] {D : DataDecider S C E Ev} {P : Projection Ev R}
    {s : ISys K Pid Ev R} (r : IReachable D P s) : LogValid D s.log := by
  induction r with
  | init => intro j; simpa [flat] using (Valid.nil : D.Valid [])
  | @step s t r st ih =>
    cases st with
    | plain t _ _ => exact ih
    | duplicate k _ => exact ih
    | append i k c evs hdec hl _ =>
      intro j
      by_cases hj : j ≤ s.log.length
      · rw [List.take_append_of_le_length hj]; exact ih j
      · have htake : (s.log ++ [(k, evs)]).take j = s.log ++ [(k, evs)] :=
          List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
        rw [htake]
        have hs := (ireachable_iinv r).stream
        have hinv := freachable_inv (ireachable_freachable r)
        have heq := known_eq_stream hinv hl
        have hflat : flat (s.log ++ [(k, evs)]) = s.sys.stream ++ evs := by simp [flat, hs]
        rw [hflat]
        exact .snoc c evs hinv.valid (heq ▸ hdec)

/-- Whether a command id (if any) is already recorded. -/
def recorded {K : Type} [DecidableEq K] (log : List (Option K × List Ev)) : Option K → Bool
  | some k => decide (k ∈ ids log)
  | none => false

def iexecCommand {K : Type} [DecidableEq K] (D : DataDecider S C E Ev) (s : ISys K Nat Ev R)
    (i : Nat) (k : Option K) (c : C) : ISys K Nat Ev R × Outcome :=
  if recorded s.log k then (s, .duplicate)
  else match D.decide (D.replay (s.sys.procs i).known) c with
    | .error _ => (s, .rejected)
    | .ok evs =>
      if (s.sys.procs i).known.length = s.sys.stream.length then
        (⟨appended s.sys i evs, s.log ++ [(k, evs)]⟩, .accepted)
      else (s, .conflict)

def iexec {K : Type} [DecidableEq K] (D : DataDecider S C E Ev) (P : Projection Ev R) (s : ISys K Nat Ev R) :
    IAction K C → ISys K Nat Ev R × Outcome
  | .command i k c => iexecCommand D s i k c
  | .deliver i j =>
    if j < s.log.length ∧ (s.sys.procs i).snap.2 = (flat (s.log.take j)).length then
      (⟨{ s.sys with procs := upd s.sys.procs i { s.sys.procs i with known := s.sys.stream.take (flat (s.log.take (j + 1))).length } }, s.log⟩, .delivered)
    else (s, .stale)
  | .other (.command i c) => iexecCommand D s i none c
  | .other a => (⟨(exec D P s.sys a).1, s.log⟩, (exec D P s.sys a).2)

theorem iexecCommand_sound {K : Type} [DecidableEq K] (D : DataDecider S C E Ev) (P : Projection Ev R)
    (s : ISys K Nat Ev R) (i : Nat) (k : Option K) (c : C) :
    (iexecCommand D s i k c).1 = s ∨ IStep D P s (iexecCommand D s i k c).1 := by
  unfold iexecCommand
  by_cases hd : recorded s.log k = true
  · simp [hd]
  · simp only [hd]
    cases hdec : D.decide (D.replay (s.sys.procs i).known) c with
    | error e => exact .inl rfl
    | ok evs =>
      by_cases hl : (s.sys.procs i).known.length = s.sys.stream.length
      · simp only [hl, if_true]
        refine .inr (.append s i k c evs hdec hl ?_)
        intro k' hk hmem
        subst hk
        exact hd (by simp [recorded, hmem])
      · simp [hl]

/-- A non-command action does not touch the stream. -/
theorem exec_stream_eq (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Nat Ev R) (a : Action C)
    (h : ∀ i c, a ≠ .command i c) : (exec D P s a).1.stream = s.stream := by
  cases a with
  | command i c => exact absurd rfl (h i c)
  | save i =>
    simp only [exec]
    by_cases hp : (s.procs i).snap.2 = s.rm.2 ∧ (s.procs i).seen = s.gen
    · rw [if_pos hp]
    · rw [if_neg hp]
  | _ => rfl

/-- Every action of `iexec` is a step of the model with command ids, or
changes nothing (in a state where the record agrees with the stream and its
prefixes are valid histories, as in every reachable state). -/
theorem iexec_sound {K : Type} [DecidableEq K] (D : DataDecider S C E Ev) (P : Projection Ev R)
    (s : ISys K Nat Ev R) (hi : IInv s) (hv : LogValid D s.log) (a : IAction K C) :
    (iexec D P s a).1 = s ∨ IStep D P s (iexec D P s a).1 := by
  cases a with
  | command i k c => exact iexecCommand_sound D P s i k c
  | deliver i j =>
    simp only [iexec]
    by_cases hf : j < s.log.length ∧ (s.sys.procs i).snap.2 = (flat (s.log.take j)).length
    · rw [if_pos hf]
      refine .inr (.plain s _ (.inl (.recall s.sys i _ ?_)) rfl)
      have hp := flat_take_prefix s.log (j + 1)
      rw [hi.stream, ← List.prefix_iff_eq_take.1 hp]
      exact hv (j + 1)
    · rw [if_neg hf]; exact .inl rfl
  | other a =>
    cases a with
    | command i c => exact iexecCommand_sound D P s i none c
    | readStream i =>
      exact .inr (.plain s _ (.inl (.readStream s.sys i)) rfl)
    | readSnap i =>
      exact .inr (.plain s _ (.inl (.readSnap s.sys i)) rfl)
    | crash i =>
      exact .inr (.plain s _ (.inr (.crash s.sys i)) rfl)
    | loseReadModel =>
      exact .inr (.plain s _ (.inr (.loseReadModel s.sys)) rfl)
    | save i =>
      rcases exec_sound D P s.sys (.save i) with h | h
      · left
        show (⟨(exec D P s.sys (.save i)).1, s.log⟩ : ISys K Nat Ev R) = s
        rw [h]
      · exact .inr (.plain s _ h (exec_stream_eq D P s.sys (.save i) (by intro i c hc; cases hc)))

def iexecAll {K : Type} [DecidableEq K] (D : DataDecider S C E Ev) (P : Projection Ev R) (s : ISys K Nat Ev R)
    (as : List (IAction K C)) : ISys K Nat Ev R :=
  as.foldl (fun s a => (iexec D P s a).1) s

theorem iexecAll_reachable {K : Type} [DecidableEq K] (D : DataDecider S C E Ev) (P : Projection Ev R)
    {s : ISys K Nat Ev R} (r : IReachable D P s) (as : List (IAction K C)) : IReachable D P (iexecAll D P s as) := by
  induction as generalizing s with
  | nil => exact r
  | cons a as ih =>
    simp only [iexecAll, List.foldl_cons]
    apply ih
    rcases iexec_sound D P s (ireachable_iinv r) (ireachable_logValid r) a with h | h
    · rw [h]; exact r
    · exact .step r h

/-! ## Rebuilding a read model (ADR-0058), and generations (ADR-0059)

Catching up trusts the stored position, so it does not repair a damaged read
model (`corrupt_position_defeats_catch_up`). The operation that does: a
process discards the stored read model and catches up from nothing.
`rebuild` is that operation, made of actions of the model (the loss of the
read model, then read the snapshot, read the stream, save).

Discarding a read model starts a new generation of it, and a save is accepted
only from a snapshot of the stored generation. A process that read the read
model while it was damaged holds a snapshot of an earlier generation: after
the rebuild its save is refused, whatever its position
(`stale_save_refused`). The position alone does not tell such a snapshot
from a sound one (`same_generation_admits_damaged_snapshot`).

* `rebuild_recovers`: whatever was stored, and whatever the processes hold,
  the read model is afterwards the projection of the whole stream, at the
  position of its end; the stream is untouched.
* `LiveInv`: the invariant of the model, asked only of the snapshots of the
  stored generation. Every action and fault keeps it (`FStep.liveInv`), and
  it holds as soon as a damaged read model is discarded
  (`discard_then_any_steps`): from then on, whatever the processes do and in
  whatever order (the rest of the rebuild among them), the read model is the
  projection of a valid prefix of the stream.
* `rebuild_restores_inv`: after a rebuild, with no assumption on what the
  other processes hold, `Inv` holds of the system in which the snapshots of
  earlier generations (which no save accepts) are forgotten. -/

/-- Process `i` discards the stored read model and catches up from nothing. -/
def rebuild (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Nat Ev R) (i : Nat) : Sys Nat Ev R :=
  execAll D P s [.loseReadModel, .readSnap i, .readStream i, .save i]

/-- What a rebuild leaves: the stream as it was, the read model the projection
of all of it in a new generation, and the rebuilding process with the stream
and the empty snapshot of that generation. -/
theorem rebuild_eq (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Nat Ev R) (i : Nat) :
    rebuild D P s i = { stream := s.stream, rm := (P.run s.stream, s.stream.length), gen := s.gen + 1,
                        procs := upd s.procs i { known := s.stream, snap := (P.initial, 0), seen := s.gen + 1 } } := by
  have hp : upd (upd s.procs i { s.procs i with snap := (P.initial, 0), seen := s.gen + 1 }) i
        { known := s.stream, snap := (P.initial, 0), seen := s.gen + 1 }
      = upd s.procs i { known := s.stream, snap := (P.initial, 0), seen := s.gen + 1 } := by
    funext j
    by_cases hj : j = i <;> simp [upd, hj]
  simp [rebuild, execAll, exec, upd, advanced, Projection.run]
  exact hp

/-- Rebuild: from any state at all (any damage to the stored read model, any
snapshots in the hands of the processes), the read model is afterwards the
projection of the whole stream, at the position of its end. The stream is
untouched. -/
theorem rebuild_recovers (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Nat Ev R) (i : Nat) :
    (rebuild D P s i).stream = s.stream ∧ (rebuild D P s i).rm = (P.run s.stream, s.stream.length) := by
  rw [rebuild_eq]
  exact ⟨rfl, rfl⟩

/-- The actions of `exec` keep a state reachable when the read model store
can be damaged. -/
theorem execAll_creachable (D : DataDecider S C E Ev) (P : Projection Ev R) {s : Sys Nat Ev R}
    (r : CReachable D P s) (as : List (Action C)) : CReachable D P (execAll D P s as) := by
  induction as generalizing s with
  | nil => exact r
  | cons a as ih =>
    simp only [execAll, List.foldl_cons]
    apply ih
    rcases exec_sound D P s a with h | h
    · rw [h]; exact r
    · exact .step r (.inl h)

/-- A rebuild is made of steps of the model. -/
theorem rebuild_creachable (D : DataDecider S C E Ev) (P : Projection Ev R) {s : Sys Nat Ev R}
    (r : CReachable D P s) (i : Nat) : CReachable D P (rebuild D P s i) :=
  execAll_creachable D P r _

/-- No process has read a generation that is still to come. -/
def SeenInv (s : Sys Pid Ev R) : Prop := ∀ i, (s.procs i).seen ≤ s.gen

/-- The invariant of the model, asked only of the snapshots a save can still
come from: those of the stored generation. A snapshot of an earlier
generation may be anything (it was read from a read model that has been
discarded since, damaged or not). -/
structure LiveInv (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Pid Ev R) : Prop where
  valid : D.Valid s.stream
  known : ∀ i, (s.procs i).known <+: s.stream
  knownValid : ∀ i, D.Valid (s.procs i).known
  rm : Consistent D P s.stream s.rm
  snap : ∀ i, (s.procs i).seen = s.gen → Consistent D P s.stream (s.procs i).snap
  seen : SeenInv s

/-- The system with the snapshots of earlier generations forgotten. No save
is accepted from such a snapshot, so no action of the model tells the two
systems apart until the process reads again. -/
def live (P : Projection Ev R) (s : Sys Pid Ev R) : Sys Pid Ev R :=
  { s with procs := fun i => if (s.procs i).seen = s.gen then s.procs i else { s.procs i with snap := (P.initial, 0) } }

/-- Several steps in a row, faults among them. -/
inductive FSteps [DecidableEq Pid] (D : DataDecider S C E Ev) (P : Projection Ev R) : Sys Pid Ev R → Sys Pid Ev R → Prop
  | refl (s : Sys Pid Ev R) : FSteps D P s s
  | tail {s t u : Sys Pid Ev R} : FSteps D P s t → FStep D P t u → FSteps D P s u

section
variable [DecidableEq Pid] {D : DataDecider S C E Ev} {P : Projection Ev R}

theorem CStep.seenInv {s t : Sys Pid Ev R} (h : SeenInv s) (st : CStep D P s t) : SeenInv t := by
  intro j
  have hj := h j
  rcases st with (st | f) | c
  · cases st with
    | readStream i => by_cases e : j = i <;> simp_all [upd]
    | append i c evs _ _ => by_cases e : j = i <;> simp_all [upd]
    | conflict i _ => exact hj
    | readSnap i => by_cases e : j = i <;> simp_all [upd]
    | save i _ _ => exact hj
    | saveRefused i _ => exact hj
    | recall i n _ => by_cases e : j = i <;> simp_all [upd]
  · cases f with
    | crash i => by_cases e : j = i <;> simp_all [upd, fresh]
    | loseReadModel => exact Nat.le_succ_of_le hj
  · cases c with
    | readModel x => exact hj

/-- Also when the read model store can be damaged. -/
theorem creachable_seenInv {s : Sys Pid Ev R} (r : CReachable D P s) : SeenInv s := by
  induction r with
  | init => exact fun _ => Nat.le_refl _
  | step _ st ih => exact CStep.seenInv ih st

omit [DecidableEq Pid] in
/-- Where nothing was damaged, the invariant gives the one of the live snapshots. -/
theorem Inv.live {s : Sys Pid Ev R} (h : Inv D P s) (hs : SeenInv s) : LiveInv D P s :=
  { valid := h.valid, known := h.known, knownValid := h.knownValid, rm := h.rm, snap := fun i _ => h.snap i, seen := hs }

omit [DecidableEq Pid] in
/-- With the snapshots of earlier generations forgotten, the invariant of the
model holds whole. -/
theorem LiveInv.inv {s : Sys Pid Ev R} (h : LiveInv D P s) : Inv D P (live P s) := by
  refine { valid := h.valid, known := fun i => ?_, knownValid := fun i => ?_, rm := h.rm, snap := fun i => ?_ }
  · simp only [live]; split <;> exact h.known i
  · simp only [live]; split <;> exact h.knownValid i
  · simp only [live]
    split
    · exact h.snap i ‹_›
    · exact consistent_initial s.stream

/-- Every action and every fault keeps the invariant of the live snapshots:
a save is accepted only from a snapshot of the stored generation, and those
are projections of valid prefixes of the stream. -/
theorem FStep.liveInv {s t : Sys Pid Ev R} (h : LiveInv D P s) (st : FStep D P s t) : LiveInv D P t := by
  have hs : StreamInv D t := CStep.streamInv ⟨h.valid, h.known, h.knownValid⟩ (.inl st)
  have hseen : SeenInv t := CStep.seenInv h.seen (.inl st)
  suffices hrs : Consistent D P t.stream t.rm ∧ ∀ i, (t.procs i).seen = t.gen → Consistent D P t.stream (t.procs i).snap from
    { valid := hs.valid, known := hs.known, knownValid := hs.knownValid, rm := hrs.1, snap := hrs.2, seen := hseen }
  rcases st with st | f
  · cases st with
    | readStream i =>
      refine ⟨h.rm, fun j hg => ?_⟩
      by_cases e : j = i
      · subst e; simpa [upd] using h.snap j (by simpa [upd] using hg)
      · simpa [upd, e] using h.snap j (by simpa [upd, e] using hg)
    | append i c evs hdec hl =>
      refine ⟨h.rm.append evs, fun j hg => ?_⟩
      by_cases e : j = i
      · subst e; simpa [upd] using (h.snap j (by simpa [upd] using hg)).append evs
      · simpa [upd, e] using (h.snap j (by simpa [upd, e] using hg)).append evs
    | conflict i _ => exact ⟨h.rm, h.snap⟩
    | readSnap i =>
      refine ⟨h.rm, fun j hg => ?_⟩
      by_cases e : j = i
      · subst e; simpa [upd] using h.rm
      · simpa [upd, e] using h.snap j (by simpa [upd, e] using hg)
    | save i hp hg => exact ⟨advanced_consistent (h.known i) (h.knownValid i) (h.snap i hg), h.snap⟩
    | saveRefused i _ => exact ⟨h.rm, h.snap⟩
    | recall i n hv =>
      refine ⟨h.rm, fun j hg => ?_⟩
      by_cases e : j = i
      · subst e; simpa [upd] using h.snap j (by simpa [upd] using hg)
      · simpa [upd, e] using h.snap j (by simpa [upd, e] using hg)
  · cases f with
    | crash i =>
      refine ⟨h.rm, fun j hg => ?_⟩
      by_cases e : j = i
      · subst e; simpa [upd, fresh] using consistent_initial (D := D) (P := P) s.stream
      · simpa [upd, e] using h.snap j (by simpa [upd, e] using hg)
    | loseReadModel =>
      refine ⟨consistent_initial s.stream, fun j hg => ?_⟩
      have hj : (s.procs j).seen ≤ s.gen := h.seen j
      have hg' : (s.procs j).seen = s.gen + 1 := hg
      exact absurd (hg' ▸ hj) (Nat.not_succ_le_self _)

theorem FSteps.liveInv {s t : Sys Pid Ev R} (h : LiveInv D P s) (st : FSteps D P s t) : LiveInv D P t := by
  induction st with
  | refl => exact h
  | tail _ st ih => exact FStep.liveInv ih st

omit [DecidableEq Pid] in
/-- Discarding the read model, whatever it was and whatever the processes
hold, gives the invariant of the live snapshots: every snapshot taken before
is now of an earlier generation. -/
theorem discard_liveInv {s : Sys Pid Ev R} (h : StreamInv D s) (hs : SeenInv s) :
    LiveInv D P { s with rm := (P.initial, 0), gen := s.gen + 1 } :=
  { valid := h.valid, known := h.known, knownValid := h.knownValid, rm := consistent_initial s.stream,
    snap := fun j hg => by
      have hj : (s.procs j).seen ≤ s.gen := hs j
      have hg' : (s.procs j).seen = s.gen + 1 := hg
      exact absurd (hg' ▸ hj) (Nat.not_succ_le_self _)
    seen := fun j => Nat.le_succ_of_le (hs j) }

/-- After a damaged read model is discarded, whatever happens next and in
whatever order (the rebuilding process reading and saving, other processes
reading, appending, saving what they hold from before the discard, crashing,
discarding again), the invariant of the live snapshots holds. In particular
a rebuild whose steps are interleaved with those of other processes never
leaves, at any moment, a read model that is not the projection of a valid
prefix of the stream. -/
theorem discard_then_any_steps {s t : Sys Pid Ev R} (r : CReachable D P s)
    (st : FSteps D P { s with rm := (P.initial, 0), gen := s.gen + 1 } t) : LiveInv D P t :=
  FSteps.liveInv (discard_liveInv (creachable_streamInv r) (creachable_seenInv r)) st

omit [DecidableEq Pid] in
/-- What a query reads under the invariant of the live snapshots. -/
theorem LiveInv.read_model {s : Sys Pid Ev R} (h : LiveInv D P s) :
    s.rm.1 = P.run (s.stream.take s.rm.2) ∧ D.Valid (s.stream.take s.rm.2) :=
  h.rm.2

/-- Under the invariant of the live snapshots, one undisturbed catch-up by
any process (also one that holds a snapshot of an earlier generation: it
reads again) makes the read model the projection of the whole stream. -/
theorem LiveInv.catch_up {s : Sys Pid Ev R} (h : LiveInv D P s) (i : Pid) :
    ∃ s₁ s₂ s₃, Step D P s s₁ ∧ Step D P s₁ s₂ ∧ Step D P s₂ s₃ ∧
      s₃.stream = s.stream ∧ s₃.rm.2 = s.stream.length ∧ s₃.rm.1 = P.run s.stream :=
  catch_up_of h.valid h.rm i

end

/-- The actions of `exec`, as steps in a row. -/
theorem execAll_fsteps (D : DataDecider S C E Ev) (P : Projection Ev R) (s : Sys Nat Ev R) (as : List (Action C)) :
    FSteps D P s (execAll D P s as) := by
  suffices h : ∀ (as : List (Action C)) (s₀ s : Sys Nat Ev R), FSteps D P s₀ s → FSteps D P s₀ (execAll D P s as) from
    h as s s (.refl s)
  intro as
  induction as with
  | nil => exact fun _ _ h => h
  | cons a as ih =>
    intro s₀ s h
    simp only [execAll, List.foldl_cons]
    apply ih
    rcases exec_sound D P s a with e | f
    · rw [e]; exact h
    · exact .tail h f

/-- After a rebuild, with no assumption on what the other processes hold,
the invariant of the live snapshots holds: the read model is, and under every
further action and fault stays, the projection of a valid prefix of the
stream. -/
theorem rebuild_liveInv {D : DataDecider S C E Ev} {P : Projection Ev R} {s : Sys Nat Ev R}
    (r : CReachable D P s) (i : Nat) : LiveInv D P (rebuild D P s i) :=
  discard_then_any_steps r (execAll_fsteps D P _ [.readSnap i, .readStream i, .save i])

/-- After a rebuild, with no assumption on what the other processes hold,
the invariant of the model holds of the system in which the snapshots of
earlier generations are forgotten. (Of the system as it is, `Inv` cannot
hold: a process may still hold the damaged snapshot it read. What changed is
that it can no longer save it.) -/
theorem rebuild_restores_inv {D : DataDecider S C E Ev} {P : Projection Ev R} {s : Sys Nat Ev R}
    (r : CReachable D P s) (i : Nat) : Inv D P (live P (rebuild D P s i)) :=
  (rebuild_liveInv r i).inv

/-- After a rebuild, the save of any other process is refused until that
process reads the read model again: what it holds was read before the
rebuild, whatever it is and whatever its position. -/
theorem stale_save_refused (D : DataDecider S C E Ev) (P : Projection Ev R) {s : Sys Nat Ev R}
    (hs : SeenInv s) (i j : Nat) (hj : j ≠ i) :
    exec D P (rebuild D P s i) (.save j) = (rebuild D P s i, .refused) := by
  rw [rebuild_eq]
  have hne : (s.procs j).seen ≠ s.gen + 1 := by
    have := hs j
    omega
  simp [exec, upd, hj, hne]

/-! ### The problem and its fix, on a counter -/

/-- A counter: every command is accepted and adds one event. -/
def counter : DataDecider Nat Unit Unit Unit := { initial := 0, decide := fun _ _ => .ok [()], evolve := fun n _ => n + 1 }

def noModel : Projection Unit Unit := { initial := (), apply := fun _ _ => () }

/-- Without ids: a process appends, crashes, reads again and sends the same
command again. It is applied twice. -/
theorem resent_command_applies_twice :
    ∃ s : Sys Nat Unit Unit, FReachable counter noModel s ∧ s.stream = [(), ()] :=
  ⟨execAll counter noModel (init noModel) [.readStream 0, .command 0 (), .crash 0, .readStream 0, .command 0 ()],
   execAll_reachable counter noModel .init _, rfl⟩

/-- With the same id on both copies: the second is refused as a duplicate and
the stream has the one event. -/
theorem resent_command_with_id_applies_once :
    ∃ s : ISys Nat Nat Unit Unit, IReachable counter noModel s ∧ s.sys.stream = [()] ∧ ids s.log = [7] :=
  ⟨iexecAll counter noModel ⟨init noModel, []⟩
      [.other (.readStream 0), .command 0 (some 7) (), .other (.crash 0), .other (.readStream 0), .command 0 (some 7) ()],
   iexecAll_reachable counter noModel .init _, rfl, rfl⟩

/-- A damaged read model whose position claims the end of the stream is not
repaired by catching up: nothing seems to be pending. (Stored: model 5 at
position 1; the projection of the one event is 1.) -/
theorem corrupt_position_defeats_catch_up :
    let count : Projection Unit Nat := { initial := 0, apply := fun n _ => n + 1 }
    let s : Sys Nat Unit Nat := { stream := [()], rm := (5, 1), procs := fun _ => fresh count }
    (execAll counter count s [.readSnap 0, .readStream 0, .save 0]).rm = (5, 1) ∧ count.run [()] ≠ 5 := by
  intro count s
  exact ⟨rfl, by decide⟩

/-- The scenario generations are for. Stored: model 5 at position 1 (the
projection of the one event is 1). Process 1 reads it; process 0 rebuilds,
giving the projection 1, and appends a second event; process 1 reads the
stream and saves. The position fits, the generation does not: the save is
refused and the read model stays the projection. Once process 1 has read the
read model again, its save is accepted and gives the projection of both
events. -/
theorem damaged_snapshot_refused_after_rebuild :
    let count : Projection Unit Nat := { initial := 0, apply := fun n _ => n + 1 }
    let s : Sys Nat Unit Nat := { stream := [()], rm := (5, 1), procs := fun _ => fresh count }
    let rebuilt := rebuild counter count (execAll counter count s [.readSnap 1]) 0
    let t := execAll counter count rebuilt [.command 0 (), .readStream 1]
    rebuilt.rm = (1, 1) ∧ ((t.procs 1).snap = (5, 1) ∧ t.rm.2 = 1) ∧
      (exec counter count t (.save 1)).2 = .refused ∧ (exec counter count t (.save 1)).1.rm = (1, 1) ∧
      (execAll counter count t [.save 1, .readSnap 1, .save 1]).rm = (2, 2) ∧ count.run [(), ()] = 2 := by
  intro count s rebuilt t
  exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Why the generation must advance. The same scenario, with the projection
put back in place without a new generation (as a rebuild that only overwrote
the read model would do): the damaged snapshot of process 1 is at the stored
position, its save is accepted, and the read model is 6 at position 2, where
the projection is 2. The position alone does not tell a snapshot read before
the rebuild from one read after it. -/
theorem same_generation_admits_damaged_snapshot :
    let count : Projection Unit Nat := { initial := 0, apply := fun n _ => n + 1 }
    let s : Sys Nat Unit Nat := { stream := [()], rm := (5, 1), procs := fun _ => fresh count }
    let put : Sys Nat Unit Nat := { execAll counter count s [.readSnap 1] with rm := (count.run [()], 1) }
    put.rm = (1, 1) ∧
      (execAll counter count put [.readStream 0, .command 0 (), .readStream 1, .save 1]).rm = (6, 2) ∧
      count.run [(), ()] = 2 := by
  intro count s put
  exact ⟨rfl, rfl, rfl⟩

end DomainC.Runtime
