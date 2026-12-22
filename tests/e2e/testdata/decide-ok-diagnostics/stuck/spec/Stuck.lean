import DomainC.Model.DataDecider
import DomainC.Model.DecideOk
/-! A decision `decide_ok` cannot reduce: after the condition it returns the
result of another function instead of `.ok` / `.error`. -/
namespace Stuck
open DomainC

inductive Command where | add (n : Nat) | reset
inductive Event where | added (n : Nat) | wasReset
inductive Error where | zero | empty

def other (s : Nat) (n : Nat) : Except Error (List Event) :=
  if s + n ≤ 100 then .ok [.added n] else .error .empty

def decide (s : Nat) (c : Command) : Except Error (List Event) :=
  match c with
  | .add n => if n = 0 then .error .zero else other s n
  | .reset => .ok [.wasReset]

def evolve (s : Nat) (e : Event) : Nat :=
  match e with
  | .added n => s + n
  | .wasReset => 0

def decider : DataDecider Nat Command Error Event := ⟨0, decide, evolve⟩

theorem step_preserves : ∀ s c t, s ≤ 100 → decider.step s c = .ok t → t ≤ 100 :=
  decider.step_preserves_of (· ≤ 100) fun s c evs hs hd => by
    cases c with
    | add n => decide_ok hd; omega
    | reset => decide_ok hd; simp

end Stuck
