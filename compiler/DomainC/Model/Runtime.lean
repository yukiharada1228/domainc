import DomainC.Model.DataDecider
/-!
# The execution rules of the generated application, as a model (ADR-0049)

`generate --arch clean` emits, around the pure functions, a fixed procedure:
load the events, replay, decide, append with an expected version; then bring
the read models up to date with a save that is conditional on the position
read (ADR-0047, ADR-0048). This file states that procedure as a transition
system over one aggregate and one read model and proves what it guarantees
under arbitrary interleaving of any number of processes.

* `Sys`: the stored stream, the stored read model with its position, and for
  every process what it last read (a copy of the stream, a snapshot).
* `Step`: the atomic actions. A process reads the stream, appends the events
  decided on its copy when the stream still has the length of that copy,
  reads the snapshot, or saves a snapshot advanced by the events of its copy
  when the stored position is still the one it read.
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

/-- One aggregate: its event stream, its stored read model (with the number
of events applied to it), and the processes working on it. -/
structure Sys (Pid Ev R : Type) where
  stream : List Ev
  rm : R × Nat
  procs : Pid → Local Ev R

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
      Step D P s { s with procs := upd s.procs i { s.procs i with snap := s.rm } }
  /-- Save the advanced snapshot, the stored one being at the position read. -/
  | save (s : Sys Pid Ev R) (i : Pid) :
      (s.procs i).snap.2 = s.rm.2 → Step D P s { s with rm := advanced P (s.procs i) }
  /-- The stored read model moved on: nothing is saved. -/
  | saveRefused (s : Sys Pid Ev R) (i : Pid) :
      (s.procs i).snap.2 ≠ s.rm.2 → Step D P s s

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

/-- Catching up: a process that reads the snapshot, reads the stream and
saves, with no other action in between, leaves the read model at the end of
the stream, equal to the projection of the whole stream. The stream itself
is unchanged. Every appended event is therefore reflected in the read model
after one undisturbed catch-up, however many updates were missed before. -/
theorem catch_up {s : Sys Pid Ev R} (h : Inv D P s) (i : Pid) :
    ∃ s₁ s₂ s₃, Step D P s s₁ ∧ Step D P s₁ s₂ ∧ Step D P s₂ s₃ ∧
      s₃.stream = s.stream ∧ s₃.rm.2 = s.stream.length ∧ s₃.rm.1 = P.run s.stream := by
  let s₁ : Sys Pid Ev R := { s with procs := upd s.procs i { s.procs i with snap := s.rm } }
  let s₂ : Sys Pid Ev R := { s₁ with procs := upd s₁.procs i { s₁.procs i with known := s₁.stream } }
  have hproc : s₂.procs i = { known := s.stream, snap := s.rm } := by simp [s₂, s₁, upd]
  have hguard : (s₂.procs i).snap.2 = s₂.rm.2 := by rw [hproc]
  refine ⟨s₁, s₂, _, .readSnap s i, .readStream s₁ i, .save s₂ i hguard, rfl, ?_, ?_⟩
  · have hle := h.rm.1
    simp only [hproc, advanced, List.length_drop]
    omega
  · have hc : Consistent D P s.stream (advanced P { known := s.stream, snap := s.rm }) :=
      advanced_consistent (List.prefix_refl _) h.valid h.rm
    have hlen : (advanced P ({ known := s.stream, snap := s.rm } : Local Ev R)).2 = s.stream.length := by
      have hle := h.rm.1
      simp only [advanced, List.length_drop]
      omega
    have := hc.2.1
    rw [hlen, List.take_length] at this
    simpa [hproc] using this

end

/-! ## Faults (ADR-0051)

Two things that go wrong outside the procedure itself:

* `crash`: a process stops and starts again with nothing in hand. Whatever it
  had read is gone; whatever it had written is stored. Stopping between the
  append and the save of the read model is the case that matters: the events
  are stored and the read model has not seen them.
* `loseReadModel`: the stored read model is gone (the store was wiped, or the
  read model is being rebuilt). It is back to the initial model at position 0.

The event stream is the source of truth and is assumed durable: no fault
touches it. The actions themselves stay atomic. -/

/-- A process that has just started: no copy of the stream, no snapshot. -/
def fresh (P : Projection Ev R) : Local Ev R := { known := [], snap := (P.initial, 0) }

inductive Fault [DecidableEq Pid] (P : Projection Ev R) : Sys Pid Ev R → Sys Pid Ev R → Prop
  | crash (s : Sys Pid Ev R) (i : Pid) : Fault P s { s with procs := upd s.procs i (fresh P) }
  | loseReadModel (s : Sys Pid Ev R) : Fault P s { s with rm := (P.initial, 0) }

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
  | read | accepted | rejected | conflict | saved | refused | crashed | lost
  deriving DecidableEq, Repr

def Outcome.name : Outcome → String
  | .read => "read" | .accepted => "accepted" | .rejected => "rejected"
  | .conflict => "conflict" | .saved => "saved" | .refused => "refused"
  | .crashed => "crashed" | .lost => "lost"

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
  | .readSnap i => ({ s with procs := upd s.procs i { s.procs i with snap := s.rm } }, .read)
  | .save i =>
    if (s.procs i).snap.2 = s.rm.2 then ({ s with rm := advanced P (s.procs i) }, .saved) else (s, .refused)
  | .crash i => ({ s with procs := upd s.procs i (fresh P) }, .crashed)
  | .loseReadModel => ({ s with rm := (P.initial, 0) }, .lost)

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
    by_cases hp : (s.procs i).snap.2 = s.rm.2
    · simp only [hp, if_true]
      exact .inr (.inl (.save s i hp))
    · simp [hp]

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

end DomainC.Runtime
