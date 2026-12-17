/-! #92: two record parameters, each with enum fields, for translation
validation (the second parameter must be split in every case of the first). -/
namespace TwoRec

inductive Mode where | off | on | paused
  deriving DecidableEq, Repr
inductive Tier where | free | paid
  deriving DecidableEq, Repr
inductive Kind where | start | stop | upgrade
  deriving DecidableEq, Repr
inductive Err where | already | notOn
  deriving DecidableEq, Repr

structure St where
  mode : Mode
  tier : Tier
  n : Nat
  deriving DecidableEq, Repr

structure Cmd where
  kind : Kind
  tier : Tier
  amt : Nat
  deriving DecidableEq, Repr

def step (s : St) (c : Cmd) : Except Err St :=
  if c.kind = .start then
    if s.mode = .on then .error .already else .ok { s with mode := .on, n := s.n + c.amt }
  else if c.kind = .stop then
    if s.mode = .on then .ok { s with mode := .off } else .error .notOn
  else if s.mode = .on ∧ c.tier ≠ s.tier then .ok { s with tier := c.tier, n := s.n * 2 }
  else .error .notOn

def total (s : St) (cs : List Cmd) : Nat := cs.foldl (fun t c => if c.kind = .start ∧ s.tier = .paid then t + c.amt else t) s.n

end TwoRec
