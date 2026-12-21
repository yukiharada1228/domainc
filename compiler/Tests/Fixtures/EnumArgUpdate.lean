/-! #173: an enum constant passed to a helper definition, and a record update
of two fields under an `if` inside `map`. -/
namespace EnumArgUpdateFix

inductive St where | a | b | c
  deriving DecidableEq, Repr

structure R where
  id : Nat
  st : St
  deriving DecidableEq, Repr

structure I where
  k : Nat
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

structure S where
  rs : List R
  is : List I
  deriving DecidableEq, Repr

inductive E where
  | toB (id : Nat)
  | toC (id : Nat)
  | take (k q : Nat)
  deriving DecidableEq, Repr

def setSt (rs : List R) (id : Nat) (st : St) : List R :=
  rs.map (fun r => if r.id = id then { r with st := st } else r)

def evolve (s : S) (e : E) : S :=
  match e with
  | .toB id => { s with rs := setSt s.rs id .b }
  | .toC id => { s with rs := setSt s.rs id .c }
  | .take k q => { s with is := s.is.map (fun i => if i.k = k then { i with x := i.x - q, y := i.y - q } else i) }

theorem evolve_nil (e : E) : (evolve ⟨[], []⟩ e).rs.length = 0 := by cases e <;> rfl

end EnumArgUpdateFix
