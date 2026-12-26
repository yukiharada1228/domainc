import DomainC.Model.DataDecider
/-! ADR-0047: the command is an enum: one use case per value, without input
fields. Events are an enum too. -/
namespace Toggle
open DomainC

structure State where
  lit : Bool
  flips : Nat
  deriving DecidableEq, Repr

inductive Command where | turnOn | turnOff | reset
  deriving DecidableEq, Repr

inductive Event where | turnedOn | turnedOff | cleared
  deriving DecidableEq, Repr

inductive Error where | alreadyOn | alreadyOff
  deriving DecidableEq, Repr

def initial : State := { lit := false, flips := 0 }

def decide (s : State) (c : Command) : Except Error (List Event) :=
  if c = .turnOn then (if s.lit then .error .alreadyOn else .ok [.turnedOn])
  else if c = .turnOff then (if s.lit then .ok [.turnedOff] else .error .alreadyOff)
  else .ok [.cleared]

def evolve (s : State) (e : Event) : State :=
  if e = .turnedOn then { lit := true, flips := s.flips + 1 }
  else if e = .turnedOff then { lit := false, flips := s.flips + 1 }
  else { lit := false, flips := 0 }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

end Toggle
