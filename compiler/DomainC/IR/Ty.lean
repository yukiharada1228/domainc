/-!
# IR types (P2, ADR-0012)

The closed MVP type set of the plan §6: Bool, Unit, Nat, Int, Enum, Product,
Sum, Option, Result. Strings, lists and recursion are deliberately absent.
-/
namespace DomainC.IR

inductive Ty where
  | bool | unit | nat | int
  /-- Nominal enumeration; constructors are identified by index. -/
  | enum (name : String) (ctors : List String)
  | prod (a b : Ty)
  | sum (a b : Ty)
  | option (a : Ty)
  | result (e a : Ty)
  /-- Nominal record: field names over a right-nested product `t` (#49).
  Purely a naming annotation: it denotes exactly `t`. -/
  | named (name : String) (fields : List String) (t : Ty)
  /-- Finite lists (D20); processed only by the structural `foldl`. -/
  | list (a : Ty)
  deriving DecidableEq, Repr, Inhabited

/-- Denotation of IR types as Lean types. -/
@[reducible] def Ty.denote : Ty → Type
  | .bool => Bool
  | .unit => Unit
  | .nat => Nat
  | .int => Int
  | .enum _ cs => Fin cs.length
  | .prod a b => a.denote × b.denote
  | .sum a b => a.denote ⊕ b.denote
  | .option a => Option a.denote
  | .result e a => Except e.denote a.denote
  | .named _ _ t => t.denote
  | .list a => List a.denote

instance Ty.decEq : (τ : Ty) → DecidableEq τ.denote
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .nat => inferInstanceAs (DecidableEq Nat)
  | .int => inferInstanceAs (DecidableEq Int)
  | .enum _ cs => inferInstanceAs (DecidableEq (Fin cs.length))
  | .prod a b =>
    have := Ty.decEq a; have := Ty.decEq b
    inferInstanceAs (DecidableEq (a.denote × b.denote))
  | .sum a b =>
    have := Ty.decEq a; have := Ty.decEq b
    inferInstanceAs (DecidableEq (a.denote ⊕ b.denote))
  | .option a =>
    have := Ty.decEq a
    inferInstanceAs (DecidableEq (Option a.denote))
  | .result e a =>
    have := Ty.decEq e; have := Ty.decEq a
    fun x y => match x, y with
      | .ok u, .ok v => if h : u = v then isTrue (h ▸ rfl) else isFalse (by intro hh; cases hh; exact h rfl)
      | .error u, .error v => if h : u = v then isTrue (h ▸ rfl) else isFalse (by intro hh; cases hh; exact h rfl)
      | .ok _, .error _ => isFalse (by intro hh; cases hh)
      | .error _, .ok _ => isFalse (by intro hh; cases hh)
  | .named _ _ t => Ty.decEq t
  | .list a =>
    have := Ty.decEq a
    inferInstanceAs (DecidableEq (List a.denote))

/-- Typing contexts: de Bruijn, innermost variable first. -/
abbrev Ctx := List Ty

namespace Ty
/-- Split a right-nested product into exactly `n` components (`n ≥ 1`). -/
def components : Nat → Ty → Option (List Ty)
  | 0, .unit => some []
  | 0, _ => none
  | 1, t => some [t]
  | n + 2, .prod a b => (components (n + 1) b).map (a :: ·)
  | _, _ => none

/-- Split a right-nested sum into exactly `n ≥ 1` alternatives. -/
def alternatives : Nat → Ty → Option (List Ty)
  | 0, _ => none
  | 1, t => some [t]
  | n + 2, .sum a b => (alternatives (n + 1) b).map (a :: ·)
  | _, _ => none

/-- A variant (#82): an inductive whose constructors carry data, encoded as
`named T [c₁, …, cₙ] (sum A₁ (sum A₂ … Aₙ))` with `n ≥ 2` alternatives, one
per constructor (each `Aᵢ` a record of the constructor's fields). `named` is
a transparent wrapper, so the semantics is that of the nested sum. A record
never has this shape (its payload splits into a product). -/
def isVariant : Ty → Bool
  | .named _ cs t => cs.length ≥ 2 && (t.alternatives cs.length).isSome && (t.components cs.length).isNone
  | _ => false
end Ty

end DomainC.IR
