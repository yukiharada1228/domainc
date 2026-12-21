import DomainC.Model.DataDecider
/-! #175: a definition whose translation validation does not close (a record
literal with an enum constant passed to a helper, #179), so `ir` stays
not_verified; the reason must reach the manifest and name the definition. -/
namespace Probe

inductive K where | a | b
  deriving DecidableEq, Repr

structure R where
  k : K
  n : Nat
  deriving DecidableEq, Repr

def score (r : R) : Nat := match r.k with | .a => r.n | _ => 0

def useRec (n : Nat) : Nat := score ⟨.a, n⟩

theorem useRec_id (n : Nat) : useRec n = n := rfl

end Probe
