import DomainC.Model.DataDecider
/-!
# Timers (a participant of the checkout saga, ADR-0067 stage 5)

A saga books a deadline here as a command (`schedule`), and cancels it when
its outcome is decided (`cancel`). Something outside domainc (a cron job, a
scheduler) sends `fire` with the time it read (`now`): the timer fires only
when the deadline has come, has not been cancelled and has not fired yet.
Its `fired` event, appended with the saga id, reaches the saga through
`deliver` as the timeout fact (option B of ADR-0067 stage 4): time enters as
an argument of a command, never by asking a clock.

The deadline's time is called `due` (`at` is a keyword of Lean).
-/
namespace Domain.Timer
open DomainC

structure Entry where
  deadline : Nat
  due : Nat
  cancelled : Bool
  fired : Bool
  deriving DecidableEq, Repr

inductive Command where
  | schedule (deadline due : Nat)
  | cancel (deadline : Nat)
  | fire (deadline now : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | scheduled (deadline due : Nat)
  | cancelled (deadline : Nat)
  | fired (deadline : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | duplicateDeadline | unknownDeadline | alreadyCancelled | alreadyFired | notDue
  deriving DecidableEq, Repr

structure State where
  entries : List Entry
  deriving DecidableEq, Repr

def initial : State := { entries := [] }

def findEntry (s : State) (d : Nat) : Option Entry := s.entries.find? (fun e => e.deadline = d)

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .schedule d due => match findEntry s d with
    | some _ => .error .duplicateDeadline
    | none => .ok [.scheduled d due]
  | .cancel d => match findEntry s d with
    | none => .error .unknownDeadline
    | some e =>
      if e.fired then .error .alreadyFired
      else if e.cancelled then .error .alreadyCancelled
      else .ok [.cancelled d]
  | .fire d now => match findEntry s d with
    | none => .error .unknownDeadline
    | some e =>
      if e.fired then .error .alreadyFired
      else if e.cancelled then .error .alreadyCancelled
      else if now < e.due then .error .notDue
      else .ok [.fired d]

def evolve (s : State) (e : Event) : State :=
  match e with
  | .scheduled d due => { entries := s.entries ++ [⟨d, due, false, false⟩] }
  | .cancelled d => { entries := s.entries.map fun x => if x.deadline = d then { x with cancelled := true } else x }
  | .fired d => { entries := s.entries.map fun x => if x.deadline = d then { x with fired := true } else x }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

/-! ## Proofs -/

/-- The deadline is closed: it has been cancelled or has fired. -/
def Closed (d : Nat) (s : State) : Prop :=
  ∃ e, findEntry s d = some e ∧ (e.cancelled = true ∨ e.fired = true)

theorem find_map_flag (l : List Entry) (d : Nat) (f : Entry → Entry) (hf : ∀ x, (f x).deadline = x.deadline) :
    (l.map f).find? (fun e => e.deadline = d) = (l.find? (fun e => e.deadline = d)).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, hf]
    split <;> simp_all

/-- No event reopens a deadline. -/
theorem closed_evolve {d : Nat} {s : State} (h : Closed d s) (ev : Event) : Closed d (evolve s ev) := by
  obtain ⟨e, he, hc⟩ := h
  cases ev with
  | scheduled d' due =>
    refine ⟨e, ?_, hc⟩
    simp only [findEntry, evolve] at he ⊢
    rw [List.find?_append, he]; rfl
  | cancelled d' =>
    refine ⟨if e.deadline = d' then { e with cancelled := true } else e, ?_, ?_⟩
    · simp only [findEntry, evolve] at he ⊢
      rw [find_map_flag _ _ _ (fun x => by split <;> rfl), he]; rfl
    · split <;> simp_all
  | fired d' =>
    refine ⟨if e.deadline = d' then { e with fired := true } else e, ?_, ?_⟩
    · simp only [findEntry, evolve] at he ⊢
      rw [find_map_flag _ _ _ (fun x => by split <;> rfl), he]; rfl
    · split <;> simp_all

theorem closed_evolveAll {d : Nat} {s : State} (h : Closed d s) (evs : List Event) :
    Closed d (decider.evolveAll s evs) := by
  induction evs generalizing s with
  | nil => exact h
  | cons ev evs ih => exact ih (closed_evolve h ev)

/-- A closed deadline does not fire. -/
theorem fire_closed {d : Nat} {s : State} (h : Closed d s) (now : Nat) : ∃ err, decide s (.fire d now) = .error err := by
  obtain ⟨e, he, hc⟩ := h
  simp only [decide, he]
  rcases hc with hc | hc
  · split <;> exact ⟨_, rfl⟩
  · simp [hc]

theorem find_after_flag {s : State} {d : Nat} {e : Entry} (he : findEntry s d = some e) (f : Entry → Entry)
    (hf : ∀ x, (f x).deadline = x.deadline) :
    findEntry { entries := s.entries.map fun x => if x.deadline = d then f x else x } d = some (f e) := by
  simp only [findEntry] at he ⊢
  rw [find_map_flag _ _ _ (fun x => by split <;> simp [hf])]
  rw [he]
  have : e.deadline = d := by simpa using List.find?_some he
  simp [this]

/-- Firing or cancelling a deadline closes it. -/
theorem fire_closes {s : State} {d now : Nat} {evs : List Event} (hd : decide s (.fire d now) = .ok evs) :
    Closed d (decider.evolveAll s evs) := by
  simp only [decide] at hd
  cases he : findEntry s d with
  | none => simp [he] at hd
  | some e =>
    simp only [he] at hd
    split at hd; · simp at hd
    split at hd; · simp at hd
    split at hd; · simp at hd
    simp only [Except.ok.injEq] at hd; subst hd
    exact ⟨{ e with fired := true }, find_after_flag he (fun x => { x with fired := true }) (fun _ => rfl), by simp⟩

theorem cancel_closes {s : State} {d : Nat} {evs : List Event} (hd : decide s (.cancel d) = .ok evs) :
    Closed d (decider.evolveAll s evs) := by
  simp only [decide] at hd
  cases he : findEntry s d with
  | none => simp [he] at hd
  | some e =>
    simp only [he] at hd
    split at hd; · simp at hd
    split at hd; · simp at hd
    simp only [Except.ok.injEq] at hd; subst hd
    exact ⟨{ e with cancelled := true }, find_after_flag he (fun x => { x with cancelled := true }) (fun _ => rfl), by simp⟩

/-- A deadline fires at most once: after `fire` is accepted, no later `fire`
of the same deadline is accepted, whatever was appended in between. -/
theorem fire_at_most_once (h : List Event) (d now : Nat) (evs : List Event)
    (hd : decider.decide (decider.replay h) (.fire d now) = .ok evs) (h' : List Event) (now' : Nat) :
    ∃ err, decider.decide (decider.replay (h ++ evs ++ h')) (.fire d now') = .error err := by
  rw [decider.replay_append, decider.replay_append]
  exact fire_closed (closed_evolveAll (fire_closes hd) h') now'

/-- After `cancel` is accepted, `fire` of the same deadline is refused,
whatever was appended in between. -/
theorem fire_after_cancel (h : List Event) (d : Nat) (evs : List Event)
    (hd : decider.decide (decider.replay h) (.cancel d) = .ok evs) (h' : List Event) (now : Nat) :
    ∃ err, decider.decide (decider.replay (h ++ evs ++ h')) (.fire d now) = .error err := by
  rw [decider.replay_append, decider.replay_append]
  exact fire_closed (closed_evolveAll (cancel_closes hd) h') now

/-- A deadline does not fire before its time. -/
theorem fire_not_early (s : State) (d now : Nat) (e : Entry) (he : findEntry s d = some e) (hnow : now < e.due) :
    ∃ err, decider.decide s (.fire d now) = .error err := by
  simp only [decider, decide, he]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  simp

/-- Accepted `fire` means the deadline was booked and its time has come. -/
theorem fire_due (s : State) (d now : Nat) (evs : List Event) (hd : decider.decide s (.fire d now) = .ok evs) :
    ∃ e, findEntry s d = some e ∧ e.due ≤ now := by
  simp only [decider, decide] at hd
  cases he : findEntry s d with
  | none => simp [he] at hd
  | some e =>
    simp only [he] at hd
    split at hd; · simp at hd
    split at hd; · simp at hd
    split at hd; · simp at hd
    exact ⟨e, rfl, by omega⟩

/-- The deadline is booked for `t` (the first entry of that deadline). -/
def DueAt (d t : Nat) (s : State) : Prop := ∃ e, findEntry s d = some e ∧ e.due = t

theorem dueAt_evolve {d t : Nat} {s : State} (h : DueAt d t s) (ev : Event) : DueAt d t (evolve s ev) := by
  obtain ⟨e, he, hd⟩ := h
  cases ev with
  | scheduled d' due =>
    refine ⟨e, ?_, hd⟩
    simp only [findEntry, evolve] at he ⊢
    rw [List.find?_append, he]; rfl
  | cancelled d' =>
    refine ⟨if e.deadline = d' then { e with cancelled := true } else e, ?_, ?_⟩
    · simp only [findEntry, evolve] at he ⊢
      rw [find_map_flag _ _ _ (fun x => by split <;> rfl), he]; rfl
    · split <;> simp_all
  | fired d' =>
    refine ⟨if e.deadline = d' then { e with fired := true } else e, ?_, ?_⟩
    · simp only [findEntry, evolve] at he ⊢
      rw [find_map_flag _ _ _ (fun x => by split <;> rfl), he]; rfl
    · split <;> simp_all

theorem dueAt_evolveAll {d t : Nat} {s : State} (h : DueAt d t s) (evs : List Event) :
    DueAt d t (decider.evolveAll s evs) := by
  induction evs generalizing s with
  | nil => exact h
  | cons ev evs ih => exact ih (dueAt_evolve h ev)

/-- After `schedule d due` is accepted, `fire d now` with `now < due` is
refused, whatever was appended in between. -/
theorem fire_not_before (h : List Event) (d due : Nat) (evs : List Event)
    (hd : decider.decide (decider.replay h) (.schedule d due) = .ok evs) (h' : List Event) (now : Nat) (hnow : now < due) :
    ∃ err, decider.decide (decider.replay (h ++ evs ++ h')) (.fire d now) = .error err := by
  rw [decider.replay_append, decider.replay_append]
  have hs : DueAt d due (decider.evolveAll (decider.replay h) evs) := by
    have hd' : decide (decider.replay h) (.schedule d due) = .ok evs := hd
    simp only [decide] at hd'
    cases he : findEntry (decider.replay h) d with
    | some e => rw [he] at hd'; simp at hd'
    | none =>
      rw [he] at hd'
      simp only [Except.ok.injEq] at hd'; subst hd'
      refine ⟨⟨d, due, false, false⟩, ?_, rfl⟩
      show findEntry (evolve (decider.replay h) (.scheduled d due)) d = _
      simp only [findEntry, evolve] at he ⊢
      rw [List.find?_append, he]; simp
  obtain ⟨e, he, hdue⟩ := dueAt_evolveAll hs h'
  exact fire_not_early _ d now e he (by omega)

end Domain.Timer
