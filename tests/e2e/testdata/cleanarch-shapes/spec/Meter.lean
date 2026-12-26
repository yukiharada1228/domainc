import DomainC.Model.DataDecider
/-! ADR-0046: the command is a record without a `kind` field: a single use
case `execute` takes the whole command. -/
namespace Meter
open DomainC

structure State where
  level : Nat
  deriving DecidableEq, Repr

structure Command where
  amount : Nat
  cap : Nat
  deriving DecidableEq, Repr

inductive Event where
  | added (amount : Nat)
  | capped (cap : Nat)
  deriving DecidableEq, Repr

inductive Error where | zero
  deriving DecidableEq, Repr

def initial : State := { level := 0 }

def decide (s : State) (c : Command) : Except Error (List Event) :=
  if c.amount = 0 then .error .zero
  else if c.cap < s.level + c.amount then .ok [.capped c.cap]
  else .ok [.added c.amount]

def evolve (s : State) (e : Event) : State :=
  match e with
  | .added a => { level := s.level + a }
  | .capped c => { level := c }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

/-- ADR-0047: the write model's own fold (`initial`, `evolve`) registered as
a read model, with queries on it. -/
def levelOf (s : State) : Nat := s.level

def roomUnder (s : State) (cap : Nat) : Nat := cap - s.level

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

end Meter
