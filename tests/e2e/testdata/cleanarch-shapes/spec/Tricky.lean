import DomainC.Model.DataDecider
/-! ADR-0046: variant commands whose names collide with names of the layout.

* a field `aggregateId`: the aggregate id of requests must take another name;
* a constructor `dispatch`: the controller has a method of that name;
* a constructor `pass`: a Python keyword (module and method names);
* a field `kind`: the tag of the variant in plain JSON must take another name;
* Int, Bool, Option and List fields in requests, events and the state. -/
namespace Tricky
open DomainC

structure State where
  total : Int
  flags : List Nat
  last : Option Nat
  deriving DecidableEq, Repr

inductive Command where
  | dispatch (aggregateId : Nat)
  | pass (kind : Nat) (strict : Bool)
  | adjust (delta : Int)
  | note (text : Option Nat)
  | bulk (xs : List Nat)
  deriving DecidableEq, Repr

inductive Event where
  | dispatched (aggregateId : Nat)
  | passed (kind : Nat)
  | adjusted (delta : Int)
  | noted (text : Option Nat)
  | bulked (xs : List Nat)
  deriving DecidableEq, Repr

inductive Error where | refused | empty
  deriving DecidableEq, Repr

def initial : State := { total := 0, flags := [], last := none }

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .dispatch a => .ok [.dispatched a]
  | .pass k strict => if strict then .error .refused else .ok [.passed k]
  | .adjust d => if s.total + d < 0 then .error .refused else .ok [.adjusted d]
  | .note t => .ok [.noted t]
  | .bulk xs => if xs.length = 0 then .error .empty else .ok [.bulked xs]

def evolve (s : State) (e : Event) : State :=
  match e with
  | .dispatched a => { s with flags := s.flags ++ [a] }
  | .passed k => { s with flags := s.flags ++ [k] }
  | .adjusted d => { s with total := s.total + d }
  | .noted t => { s with last := t }
  | .bulked xs => { s with flags := s.flags ++ xs }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

/-! ADR-0047: two read models. `tally` is a record with a list (queries with
and without input, returning a list, an option and the record itself);
`total` is a bare Int. -/

structure Tally where
  count : Nat
  seen : List Nat
  deriving DecidableEq, Repr

def tallyInitial : Tally := { count := 0, seen := [] }

def tallyStep (t : Tally) (e : Event) : Tally :=
  match e with
  | .dispatched a => { count := t.count + 1, seen := t.seen ++ [a] }
  | .bulked xs => { count := t.count + 1, seen := t.seen ++ xs }
  | _ => { t with count := t.count + 1 }

def seenOf (t : Tally) : List Nat := t.seen

def firstAtLeast (t : Tally) (kind : Nat) : Option Nat := t.seen.find? (fun n => kind ≤ n)

def tallyWhen (t : Tally) (strict : Bool) : Tally := if strict then tallyInitial else t

def totalInitial : Int := 0

def totalStep (t : Int) (e : Event) : Int :=
  match e with
  | .adjusted d => t + d
  | _ => t

def totalPlus (t : Int) (delta : Int) : Int := t + delta

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

end Tricky
