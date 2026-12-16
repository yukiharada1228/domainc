/-!
# Finite enumerations

A `FiniteEnum α` gives an explicit, duplicate-free list of every value of `α`
together with a stable identifier for each value. The completeness and
duplicate-freedom facts are proof fields, so an instance cannot be built
without the Lean kernel checking them.
-/
namespace DomainC

class FiniteEnum (α : Type) where
  /-- Every value, in the canonical (stable) order. -/
  all : List α
  /-- Stable identifier used in generated code and graphs. -/
  ident : α → String
  complete : ∀ a, a ∈ all
  nodup : all.Nodup
  /-- Identifiers are pairwise distinct on `all` (hence injective). -/
  identsNodup : (all.map ident).Nodup

end DomainC
