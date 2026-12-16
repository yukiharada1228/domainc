-- MUST FAIL: FiniteEnum omits a constructor, so `complete` cannot be proved.
-- EXPECT: Tactic `decide` proved that the proposition
import DomainC.Model.Finite
inductive S where | a | b deriving DecidableEq
instance : DomainC.FiniteEnum S where
  all := [.a]
  ident | .a => "a" | .b => "b"
  complete := by intro x; cases x <;> decide
  nodup := by decide
  identsNodup := by decide
