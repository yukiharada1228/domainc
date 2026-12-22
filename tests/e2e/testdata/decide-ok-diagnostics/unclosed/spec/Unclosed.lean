import DomainC.Model.DataDecider
import DomainC.Model.DecideOk
/-! A step proof that leaves the `add` command unproved: the invariant
(`total ≤ 100`) does not hold after adding without a bound. -/
namespace Unclosed
open DomainC

inductive Command where | add (n : Nat) | reset
inductive Event where | added (n : Nat) | wasReset
inductive Error where | zero | empty

def decide (s : Nat) (c : Command) : Except Error (List Event) :=
  match c with
  | .add n => if n = 0 then .error .zero else .ok [.added n]
  | .reset => if s = 0 then .error .empty else .ok [.wasReset]

def evolve (s : Nat) (e : Event) : Nat :=
  match e with
  | .added n => s + n
  | .wasReset => 0

def decider : DataDecider Nat Command Error Event := ⟨0, decide, evolve⟩

theorem step_preserves : ∀ s c t, s ≤ 100 → decider.step s c = .ok t → t ≤ 100 :=
  decider.step_preserves_of (· ≤ 100) fun s c evs hs hd => by
    cases c with
    | add n => decide_ok hd
    | reset => decide_ok hd; simp

end Unclosed
