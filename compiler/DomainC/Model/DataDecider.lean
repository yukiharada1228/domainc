import DomainC.Model.KeyedList
import DomainC.Model.DecideOk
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

end DataDecider
end DomainC
