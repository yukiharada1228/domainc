/-! #95: a decide over the product of several enum fields (5×2 state, 7×2
command = 140 cases). Translation validation must stay within the default
heartbeat budget (it exceeded 2,000,000 before #95). -/
namespace ManyEnums

inductive Status where | none | trial | active | pastDue | cancelled
  deriving DecidableEq, Repr
inductive Plan where | basic | pro
  deriving DecidableEq, Repr
inductive Kind where | startTrial | activate | fail | pay | expire | change | cancel
  deriving DecidableEq, Repr
inductive Err where | started | notTrial | notActive | notPastDue | early | same | cancelled
  deriving DecidableEq, Repr

structure St where
  status : Status
  plan : Plan
  graceUntil : Nat
  paid : Nat
  deriving DecidableEq, Repr

structure Cmd where
  kind : Kind
  plan : Plan
  day : Nat
  deriving DecidableEq, Repr

def price (p : Plan) : Nat := if p = .pro then 3000 else 1000

def decide (s : St) (c : Cmd) : Except Err St :=
  if s.status = .cancelled then .error .cancelled
  else if c.kind = .startTrial then
    if s.status = .none then .ok { s with status := .trial, plan := c.plan } else .error .started
  else if c.kind = .activate then
    if s.status = .trial then .ok { s with status := .active, paid := s.paid + price s.plan } else .error .notTrial
  else if c.kind = .fail then
    if s.status = .active then .ok { s with status := .pastDue, graceUntil := c.day + 7 } else .error .notActive
  else if c.kind = .pay then
    if s.status = .pastDue then .ok { s with status := .active, paid := s.paid + price s.plan } else .error .notPastDue
  else if c.kind = .expire then
    if s.status = .pastDue then
      if s.graceUntil ≤ c.day then .ok { s with status := .cancelled } else .error .early
    else .error .notPastDue
  else if c.kind = .change then
    if s.status = .active then
      if c.plan = s.plan then .error .same else .ok { s with plan := c.plan }
    else .error .notActive
  else if s.status = .active then .ok { s with status := .cancelled, paid := s.paid * (30 - c.day) / 30 }
  else if s.status = .trial ∨ s.status = .pastDue then .ok { s with status := .cancelled }
  else .error .notActive

end ManyEnums
