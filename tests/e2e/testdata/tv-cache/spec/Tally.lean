import DomainC.Model.DataDecider
import Limits
/-! #211: the entry whose verified generation is cached. -/
namespace Tally
open DomainC

inductive Cmd where | inc | reset
  deriving DecidableEq, Repr
inductive Ev where | incremented | wasReset
  deriving DecidableEq, Repr

def decide (s : Nat) (c : Cmd) : Except Bool (List Ev) :=
  match c with
  | .inc => if s < Limits.limit then .ok [.incremented] else .error false
  | .reset => .ok [.wasReset]

def evolve (s : Nat) (e : Ev) : Nat :=
  match e with
  | .incremented => s + 1
  | .wasReset => 0

def decider : DataDecider Nat Cmd Bool Ev := ⟨0, decide, evolve⟩

theorem step_preserves : ∀ s c t, s ≤ Limits.limit → decider.step s c = .ok t → t ≤ Limits.limit :=
  decider.step_preserves_of (· ≤ Limits.limit) fun s c evs hs hd => by
    cases c <;> simp [decider, decide] at hd
    · by_cases h : s < Limits.limit <;> simp [h] at hd; subst hd; simp [decider, DataDecider.evolveAll, evolve]; omega
    · subst hd; simp [decider, DataDecider.evolveAll, evolve]

end Tally
