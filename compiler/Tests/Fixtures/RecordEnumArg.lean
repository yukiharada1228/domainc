/-! #179: constant arguments containing enums passed to helpers: a record
literal, `some` of an enum, a list literal of enums. -/
namespace RecordEnumArgFix

inductive K where | a | b | c
  deriving DecidableEq, Repr

structure R where
  k : K
  n : Nat
  deriving DecidableEq, Repr

def score (r : R) : Nat := match r.k with | .a => r.n | .b => r.n + 1 | _ => 0

def useRec (n : Nat) : Nat := score ⟨.a, n⟩ + score ⟨.c, n⟩

def opt (o : Option K) (n : Nat) : Nat := match o with | some .a => n | some .b => n + 1 | _ => 0

def useOpt (n : Nat) : Nat := opt (some .b) n

def lst (ks : List K) : Nat := ks.foldl (fun acc k => if k = .a then acc + 1 else acc) 0

def useLst (n : Nat) : Nat := lst [.a, .b, .a] + n

theorem useRec_id (n : Nat) : useRec n = n := rfl

end RecordEnumArgFix
