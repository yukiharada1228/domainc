import DomainC.Model.KeyedList
/-!
# Deciders over data (ES Epic E06)

Unlike `DeciderSystem` (finite enumerations), a `DataDecider` works over
arbitrary Lean types (records, Int balances, lists of events). The pure
functions are written as ordinary Lean definitions, lowered to IR and
compiled; the generic theorems below are proved once.
-/
namespace DomainC

structure DataDecider (S C E Ev : Type) where
  initial : S
  decide : S → C → Except E (List Ev)
  evolve : S → Ev → S

namespace DataDecider
variable {S C E Ev : Type} (D : DataDecider S C E Ev)

def evolveAll (s : S) (evs : List Ev) : S := evs.foldl D.evolve s
def replay (h : List Ev) : S := D.evolveAll D.initial h
def step (s : S) (c : C) : Except E S := (D.decide s c).map (D.evolveAll s)

theorem replay_append (h₁ h₂ : List Ev) : D.replay (h₁ ++ h₂) = D.evolveAll (D.replay h₁) h₂ := by
  simp [replay, evolveAll, List.foldl_append]

/-- Valid histories: produced by successive successful decisions. -/
inductive Valid : List Ev → Prop
  | nil : Valid []
  | snoc {h : List Ev} (c : C) (evs : List Ev) : Valid h → D.decide (D.replay h) c = .ok evs → Valid (h ++ evs)

/-- Replay safety: an invariant preserved by every successful `step` holds
after replaying any valid history. -/
theorem replay_safe (Inv : S → Prop) (h0 : Inv D.initial)
    (pres : ∀ s c t, Inv s → D.step s c = .ok t → Inv t)
    {h : List Ev} (hv : D.Valid h) : Inv (D.replay h) := by
  induction hv with
  | nil => simpa [replay, evolveAll] using h0
  | snoc c evs _ hdec ih =>
    rw [replay_append]
    exact pres _ c _ ih (by simp [step, hdec, Except.map])

/-- `step` succeeds exactly when `decide` emits events; the new state is
those events folded into the old one (#86). -/
theorem step_ok_iff (s : S) (c : C) (t : S) :
    D.step s c = .ok t ↔ ∃ evs, D.decide s c = .ok evs ∧ D.evolveAll s evs = t := by
  unfold step
  cases D.decide s c <;> simp [Except.map]

/-- Preservation by decided events (#86): to show that `step` preserves an
invariant it suffices to show it for the events `decide` emits. This removes
the `Except.map` plumbing from domain proofs; combine with `replay_safe`. -/
theorem step_preserves_of (Inv : S → Prop)
    (h : ∀ s c evs, Inv s → D.decide s c = .ok evs → Inv (D.evolveAll s evs)) :
    ∀ s c t, Inv s → D.step s c = .ok t → Inv t := by
  intro s c t hs hst
  obtain ⟨evs, hd, rfl⟩ := (D.step_ok_iff s c t).1 hst
  exact h s c evs hs hd

/-- A Projection (read model) is a fold over the event history (E08). -/
structure Projection (Ev R : Type) where
  initial : R
  apply : R → Ev → R

def Projection.run {Ev R : Type} (P : Projection Ev R) (h : List Ev) : R := h.foldl P.apply P.initial

theorem Projection.run_append {Ev R : Type} (P : Projection Ev R) (h₁ h₂ : List Ev) :
    P.run (h₁ ++ h₂) = h₂.foldl P.apply (P.run h₁) := by
  simp [Projection.run, List.foldl_append]

/-- Event upcasting (E07): replaying upcast old events with the new decider
equals translating the old replayed state, when `evolve` commutes with the
upcast. -/
theorem upcast_replay {S' Ev' : Type} (D' : DataDecider S' C E Ev') (up : Ev → Ev') (st : S → S')
    (hinit : st D.initial = D'.initial)
    (hcomm : ∀ s e, st (D.evolve s e) = D'.evolve (st s) (up e)) (h : List Ev) :
    D'.replay (h.map up) = st (D.replay h) := by
  have key : ∀ (s : S) (h : List Ev), (h.map up).foldl D'.evolve (st s) = st (h.foldl D.evolve s) := by
    intro s h
    induction h generalizing s with
    | nil => rfl
    | cons e h ih => simp only [List.map_cons, List.foldl_cons]; rw [← hcomm]; exact ih _
  unfold replay evolveAll
  rw [← hinit]
  exact key _ h

/-- Upcast validity (ADR-0062): a valid old history, upcast, is a valid
history of the new decider, when every decision the old decider took on a
valid history is one the new decider takes, on the upcast history, with the
upcast events. The condition is only on states the old decider reaches. -/
theorem upcast_valid {S' Ev' : Type} (D' : DataDecider S' C E Ev') (up : Ev → Ev')
    (hdec : ∀ h c evs, D.Valid h → D.decide (D.replay h) c = .ok evs →
      D'.decide (D'.replay (h.map up)) c = .ok (evs.map up))
    {h : List Ev} (hv : D.Valid h) : D'.Valid (h.map up) := by
  induction hv with
  | nil => exact .nil
  | snoc c evs hv' hd ih =>
    rw [List.map_append]
    exact .snoc c (evs.map up) ih (hdec _ c evs hv' hd)

/-- `upcast_valid` from conditions on every state: `evolve` commutes with
the upcast (as in `upcast_replay`) and the new decider decides, in the
translated state, what the old one decides, upcast. -/
theorem upcast_valid_of_commute {S' Ev' : Type} (D' : DataDecider S' C E Ev') (up : Ev → Ev') (st : S → S')
    (hinit : st D.initial = D'.initial)
    (hcomm : ∀ s e, st (D.evolve s e) = D'.evolve (st s) (up e))
    (hdec : ∀ s c evs, D.decide s c = .ok evs → D'.decide (st s) c = .ok (evs.map up))
    {h : List Ev} (hv : D.Valid h) : D'.Valid (h.map up) :=
  D.upcast_valid D' up (fun h c evs _ hd => by
    rw [D.upcast_replay D' up st hinit hcomm h]; exact hdec _ c evs hd) hv

/-- The new decider's replay safety covers upcast old histories: an invariant
preserved by every step of the new decider holds after replaying any valid
old history, upcast (under the condition of `upcast_valid`). -/
theorem upcast_safe {S' Ev' : Type} (D' : DataDecider S' C E Ev') (up : Ev → Ev')
    (hdec : ∀ h c evs, D.Valid h → D.decide (D.replay h) c = .ok evs →
      D'.decide (D'.replay (h.map up)) c = .ok (evs.map up))
    (Inv : S' → Prop) (h0 : Inv D'.initial) (pres : ∀ s c t, Inv s → D'.step s c = .ok t → Inv t)
    {h : List Ev} (hv : D.Valid h) : Inv (D'.replay (h.map up)) :=
  D'.replay_safe Inv h0 pres (D.upcast_valid D' up hdec hv)

end DataDecider

/-- The condition of `upcast_valid` is needed: compatibility of the replays
(`upcast_replay`'s conclusion, ADR-0028's upcast theorems) does not make an
upcast valid history valid. Here the old decider accepts every command, the
new one none; the states and the replays agree. -/
theorem DataDecider.upcast_compatible_not_valid :
    ∃ (D D' : DataDecider Unit Unit Unit Unit) (up : Unit → Unit),
      (∀ h, D'.replay (h.map up) = D.replay h) ∧ D.Valid [()] ∧ ¬ D'.Valid ([()].map up) := by
  let D : DataDecider Unit Unit Unit Unit := ⟨(), fun _ _ => .ok [()], fun s _ => s⟩
  let D' : DataDecider Unit Unit Unit Unit := ⟨(), fun _ _ => .error (), fun s _ => s⟩
  have only_nil : ∀ h, D'.Valid h → h = [] := by
    intro h hv
    induction hv with
    | nil => rfl
    | snoc c evs _ hd _ => exact absurd hd (by simp [D'])
  refine ⟨D, D', id, fun _ => rfl, ?_, fun hv => by simpa using only_nil _ hv⟩
  have := DataDecider.Valid.snoc (D := D) () [()] .nil rfl
  simpa using this
end DomainC
