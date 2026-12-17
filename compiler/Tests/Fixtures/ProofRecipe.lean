import DomainC.Model.DataDecider
/-! #86: the recommended proof recipe for invariant preservation of a data
decider whose commands are records with a `kind` enum and nested `if`s.

1. `DataDecider.step_preserves_of` reduces `step` to the emitted events.
2. Destructure the state record; `cases` on the command kind and on the
   state's enum fields (finitely many goals).
3. `by_cases` on the remaining Boolean conditions of `decide`, then
   `simp [decide, …] at hd` computes the emitted events.
4. `subst` and close with `simp [evolveAll, evolve]` / `omega`.

Avoid `repeat' split` over the whole `decide`: with several nested
conditions it multiplies goals before simplification and can exhaust the
heartbeat budget (observed in #78). -/
namespace ProofRecipe
open DomainC

inductive Mode where | idle | running | done
  deriving DecidableEq, Repr
inductive Kind where | start | tick | finish
  deriving DecidableEq, Repr

structure Cmd where
  kind : Kind
  limit : Nat
  deriving DecidableEq, Repr

inductive EvKind where | started | ticked | finished
  deriving DecidableEq, Repr

structure Ev where
  kind : EvKind
  amount : Nat
  deriving DecidableEq, Repr

structure St where
  mode : Mode
  count : Nat
  cap : Nat
  deriving DecidableEq, Repr

def decide (s : St) (c : Cmd) : Except Unit (List Ev) :=
  if c.kind = .start then
    if s.mode = .idle then .ok [{ kind := .started, amount := c.limit }] else .error ()
  else if c.kind = .tick then
    if s.mode = .running then
      if s.count < s.cap then .ok [{ kind := .ticked, amount := 1 }] else .ok [{ kind := .finished, amount := 0 }]
    else .error ()
  else if s.mode = .running then .ok [{ kind := .finished, amount := 0 }] else .error ()

def evolve (s : St) (e : Ev) : St :=
  if e.kind = .started then { s with mode := .running, count := 0, cap := e.amount }
  else if e.kind = .ticked then { s with count := s.count + e.amount }
  else { s with mode := .done }

def D : DataDecider St Cmd Unit Ev := ⟨{ mode := .idle, count := 0, cap := 0 }, decide, evolve⟩

def Inv (s : St) : Prop := s.count ≤ s.cap

theorem step_preserves : ∀ s c t, Inv s → D.step s c = .ok t → Inv t :=
  D.step_preserves_of Inv fun ⟨md, n, cap⟩ c evs hs hd => by
    simp only [Inv, D] at *
    by_cases hlt : n < cap <;>
    cases hk : c.kind <;> cases md <;>
      simp [decide, hk, hlt] at hd <;> subst hd <;>
      simp [DataDecider.evolveAll, evolve] <;> omega

theorem count_le_cap {h : List Ev} (hv : D.Valid h) : (D.replay h).count ≤ (D.replay h).cap :=
  D.replay_safe Inv (by simp [Inv, D]) step_preserves hv

end ProofRecipe
