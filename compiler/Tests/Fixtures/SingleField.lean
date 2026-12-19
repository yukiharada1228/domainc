/-! #127: records with a single field (alone and nested), for translation
validation. -/
namespace SingleFieldFix

structure Box where
  items : List Nat
  deriving DecidableEq, Repr

structure Wrapper where
  box : Box
  deriving DecidableEq, Repr

structure Count where
  n : Nat
  deriving DecidableEq, Repr

def add (b : Box) (x : Nat) : Box := { items := b.items ++ [x] }

def total (b : Box) : Nat := b.items.foldl (fun acc x => acc + x) 0

def bump (c : Count) : Count := { n := c.n + 1 }

def unwrapAdd (w : Wrapper) (x : Nat) : Wrapper := { box := add w.box x }

theorem bump_n (c : Count) : (bump c).n = c.n + 1 := rfl

end SingleFieldFix
