import DomainC.Model.Derive
/-! Tests for `derive_finite_enum` (D23). -/
open DomainC

namespace DeriveTest
inductive Color where | red | green | blue
  deriving DecidableEq, Repr
derive_finite_enum Color

#guard (FiniteEnum.all (α := Color)) == [.red, .green, .blue]
#guard (FiniteEnum.all (α := Color)).map FiniteEnum.ident == ["red", "green", "blue"]
example : ∀ c : Color, c ∈ FiniteEnum.all := FiniteEnum.complete

inductive One where | only
  deriving DecidableEq
derive_finite_enum One
#guard (FiniteEnum.all (α := One)).length == 1

inductive WithArg where | a (n : Bool) | b
  deriving DecidableEq
/-- error: derive_finite_enum: constructor DeriveTest.WithArg.a takes arguments; write the FiniteEnum instance by hand -/
#guard_msgs in
derive_finite_enum WithArg

inductive Param (α : Type) where | x
/-- error: derive_finite_enum: DeriveTest.Param must have no parameters, indices or universe parameters -/
#guard_msgs in
derive_finite_enum Param
end DeriveTest
