import DomainC.Model.DataDecider
/-! #174: `ship` succeeds only after open → pack → weigh → label (four
earlier commands). Each step checks the token the previous one set
(`id + 1000·k`), which no boundary sample of a state has, so only the
exploration of reached states can find an accepted `ship`. `bump` makes a new
state for every sample (crowding a breadth-first exploration) and `never` is
always refused. -/
namespace Pipeline
open DomainC

structure Parcel where
  id : Nat
  token : Nat
  deriving DecidableEq, Repr

structure State where
  parcels : List Parcel
  counter : Nat
  deriving DecidableEq, Repr

inductive Command where
  | open_ (id : Nat)
  | pack (id : Nat)
  | weigh (id : Nat)
  | label (id : Nat)
  | ship (id : Nat)
  | bump (n : Nat)
  | never (id : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | opened (id : Nat)
  | stepped (id token : Nat)
  | bumped (n : Nat)
  deriving DecidableEq, Repr

inductive Error where | duplicate | unknown | wrongStep | forbidden
  deriving DecidableEq, Repr

def initial : State := { parcels := [], counter := 0 }

def find (s : State) (id : Nat) : Option Parcel := s.parcels.find? (fun p => p.id = id)

/-- The step from token `id + 1000·k` to `id + 1000·(k+1)`. -/
def step (s : State) (id k : Nat) : Except Error (List Event) :=
  match find s id with
  | none => .error .unknown
  | some p => if p.token = id + 1000 * k then .ok [.stepped id (id + 1000 * (k + 1))] else .error .wrongStep

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .open_ id => if s.parcels.any (fun p => p.id = id) then .error .duplicate else .ok [.opened id]
  | .pack id => step s id 1
  | .weigh id => step s id 2
  | .label id => step s id 3
  | .ship id => step s id 4
  | .bump n => .ok [.bumped n]
  | .never _ => .error .forbidden

def evolve (s : State) (e : Event) : State :=
  match e with
  | .opened id => { s with parcels := s.parcels ++ [⟨id, id + 1000⟩] }
  | .stepped id t => { s with parcels := s.parcels.map (fun p => if p.id = id then { p with token := t } else p) }
  | .bumped n => { s with counter := s.counter + n + 1 }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

end Pipeline
