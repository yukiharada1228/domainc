import DomainC.Model.Rules
/-! Fixture (NOT part of the Lake build): two rules apply to the same
(state, command) pair. The exclusivity obligation cannot be proved, so
`domainc verify` must fail on it (no implicit rule priority). -/
namespace Test.AmbiguousRules
open DomainC

inductive S where | a | b deriving DecidableEq, Repr
inductive C where | go deriving DecidableEq, Repr
inductive E where | no deriving DecidableEq, Repr

instance : FiniteEnum S where
  all := [.a, .b]
  ident | .a => "a" | .b => "b"
  complete := by intro x; cases x <;> decide
  nodup := by decide
  identsNodup := by decide
instance : FiniteEnum C where
  all := [.go]
  ident | .go => "go"
  complete := by intro x; cases x; decide
  nodup := by decide
  identsNodup := by decide
instance : FiniteEnum E where
  all := [.no]
  ident | .no => "no"
  complete := by intro x; cases x; decide
  nodup := by decide
  identsNodup := by decide

def system : RuleSystem where
  stateName := "S"
  commandName := "C"
  errorName := "E"
  eventName := "V"
  State := S
  Command := C
  Kind := C
  Error := E
  Event := E
  kindOf := id
  initial := .a
  noRule := .no
  rules := [
    { id := "R1", src := .a, kind := .go, outcome := .allow .b [] },
    { id := "R2", src := .a, kind := .go, outcome := .deny .no } ]

theorem exclusive : system.Exclusive := system.exclusive_of_B (by decide)

/-- Building the machine needs the (unprovable) exclusivity proof. -/
def machine : Machine := system.toMachine exclusive

end Test.AmbiguousRules
