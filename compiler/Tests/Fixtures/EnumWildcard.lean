/-! #146: a wildcard `match` on an enum field of a record found by a lookup
(the enum is not a parameter, so it is never split by `cases`). -/
namespace EnumWildcardFix

inductive St where | a | b | c | d
  deriving DecidableEq, Repr

structure R where
  id : Nat
  st : St
  deriving DecidableEq, Repr

structure S where
  rs : List R
  deriving DecidableEq, Repr

inductive E where | x | y | z
  deriving DecidableEq, Repr

def find (s : S) (id : Nat) : Option R := s.rs.find? (fun r => r.id = id)

def pick (s : S) (id n : Nat) : Except E Nat :=
  match find s id with
  | none => .error .x
  | some r =>
    match r.st with
    | .b => if n = 0 then .error .y else .ok n
    | _ => .error .z

theorem pick_none (n : Nat) : pick ⟨[]⟩ 0 n = .error .x := rfl

end EnumWildcardFix
