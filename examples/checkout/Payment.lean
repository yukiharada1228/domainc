import DomainC.Model.DataDecider
/-!
# Payment holds (a participant of the checkout saga, ADR-0067 stage 4)

An amount is held for an order up to a credit limit, then captured or
cancelled. Cancelling gives the held amount back.
-/
namespace Domain.Payment
open DomainC

structure Hold where
  order : Nat
  amount : Nat
  deriving DecidableEq, Repr

inductive Command where
  | hold (order amount : Nat)
  | cancelHold (order : Nat)
  | capture (order : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | held (order amount : Nat)
  | holdCancelled (order amount : Nat)
  | captured (order amount : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | zeroAmount | duplicateOrder | overLimit | unknownOrder
  deriving DecidableEq, Repr

structure State where
  holds : List Hold
  deriving DecidableEq, Repr

def initial : State := { holds := [] }

/-- The credit limit: the sum of the amounts held at once. -/
def limit : Nat := 1000

def total (s : State) : Nat := s.holds.foldl (fun n h => n + h.amount) 0

def findHold (s : State) (order : Nat) : Option Hold := s.holds.find? (fun h => h.order = order)

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .hold o a =>
    if a = 0 then .error .zeroAmount
    else match findHold s o with
      | some _ => .error .duplicateOrder
      | none => if total s + a ≤ limit then .ok [.held o a] else .error .overLimit
  | .cancelHold o => match findHold s o with
    | none => .error .unknownOrder
    | some h => .ok [.holdCancelled o h.amount]
  | .capture o => match findHold s o with
    | none => .error .unknownOrder
    | some h => .ok [.captured o h.amount]

def evolve (s : State) (e : Event) : State :=
  match e with
  | .held o a => { holds := s.holds ++ [⟨o, a⟩] }
  | .holdCancelled o _ => { holds := s.holds.filter (fun h => h.order ≠ o) }
  | .captured o _ => { holds := s.holds.filter (fun h => h.order ≠ o) }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

end Domain.Payment
