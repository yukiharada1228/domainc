import DomainC.Model.DataDecider
/-! #83: a project-side domain (outside the compiler). -/
namespace Counter
open DomainC

-- Side effect at compile time: shows whether domainc ran this file.
#eval show IO Unit from IO.FS.writeFile "ran.marker" "project Lean code ran"

inductive Cmd where | inc | reset
  deriving DecidableEq, Repr
inductive Ev where | incremented | wasReset
  deriving DecidableEq, Repr

def limit : Nat := 10

def decide (s : Nat) (c : Cmd) : Except Bool (List Ev) :=
  match c with
  | .inc => if s < limit then .ok [.incremented] else .error false
  | .reset => .ok [.wasReset]

def evolve (s : Nat) (e : Ev) : Nat :=
  match e with
  | .incremented => s + 1
  | .wasReset => 0

def decider : DataDecider Nat Cmd Bool Ev := ⟨0, decide, evolve⟩

theorem step_preserves : ∀ s c t, s ≤ limit → decider.step s c = .ok t → t ≤ limit :=
  decider.step_preserves_of (· ≤ limit) fun s c evs hs hd => by
    cases c <;> simp [decider, decide] at hd
    · by_cases h : s < limit <;> simp [h] at hd; subst hd; simp [decider, DataDecider.evolveAll, evolve]; omega
    · subst hd; simp [decider, DataDecider.evolveAll, evolve]

end Counter
