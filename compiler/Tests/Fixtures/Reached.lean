import DomainC.Model.DataDecider
/-! #117: an abstract state that boundary samples never contain (a list
holding 7): only an accepted command produces it, so its outgoing edges are
observed only when reached states are explored too. -/
namespace ReachedFix
open DomainC

inductive Cmd where | push | clear
  deriving DecidableEq, Repr

inductive Ev where | pushed | cleared
  deriving DecidableEq, Repr

inductive Err where | nothingToClear
  deriving DecidableEq, Repr

inductive Abs where | other | seven
  deriving DecidableEq, Repr

def decide (s : List Nat) (c : Cmd) : Except Err (List Ev) :=
  match c with
  | .push => .ok [.pushed]
  | .clear => if s.any (fun x => x = 7) then .ok [.cleared] else .error .nothingToClear

def evolve (s : List Nat) (e : Ev) : List Nat :=
  match e with
  | .pushed => 7 :: s
  | .cleared => []

def absState (s : List Nat) : Abs := if s.any (fun x => x = 7) then .seven else .other

def decider : DataDecider (List Nat) Cmd Err Ev := ⟨[], decide, evolve⟩

theorem clear_empties (s : List Nat) : evolve s .cleared = [] := rfl

end ReachedFix
