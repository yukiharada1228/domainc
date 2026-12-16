-- MUST FAIL: two values share an identifier.
-- EXPECT: Tactic `decide` proved that the proposition
import DomainC.Model.Finite
inductive S where | a | b deriving DecidableEq
instance : DomainC.FiniteEnum S where
  all := [.a, .b]
  ident | .a => "x" | .b => "x"
  complete := by intro x; cases x <;> decide
  nodup := by decide
  identsNodup := by decide
