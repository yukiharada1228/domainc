import DomainC.Model.DataDecider
/-!
# Subscription billing (dogfooding example, #78)

trial → active → pastDue → (active | cancelled), plan changes, and
cancellation with a prorated refund of the current period.

* Commands and events are records with a `kind` enum (unused fields carry
  `0`/the plan). This example predates variants (#82, ADR-0034): new code can
  declare events as an inductive with data, e.g. `| refunded (amount : Nat)`,
  and get a discriminated union in TypeScript (docs/guide.md).
* Time is explicit: every command carries the current `day`.
* The refund is based on what was actually charged for the current period
  (`lastCharge`), not on the current plan's price: after a plan change the
  current plan may be more expensive than what the customer paid.
-/
namespace Domain.Subscription
open DomainC

inductive Status where | none | trial | active | pastDue | cancelled
  deriving DecidableEq, Repr

inductive Plan where | basic | pro
  deriving DecidableEq, Repr

/-- Monthly price in yen. -/
def price (p : Plan) : Nat := if p = .pro then 3000 else 1000

/-- Length of a billing period in days. -/
def periodDays : Nat := 30

/-- Days of grace after a failed payment. -/
def graceDays : Nat := 7

/-- Prorated refund of `paid` when `used` days of the period have passed
(`0` once the period is over; Nat subtraction saturates). -/
def prorate (paid used : Nat) : Nat := paid * (periodDays - used) / periodDays

inductive CommandKind where
  | startTrial | activate | paymentFailed | paymentSucceeded | expireGrace | changePlan | cancel
  deriving DecidableEq, Repr

structure Command where
  kind : CommandKind
  plan : Plan
  day : Nat
  deriving DecidableEq, Repr

inductive EventKind where
  | trialStarted | activated | charged | paymentFailed | planChanged | cancelled | refunded
  deriving DecidableEq, Repr

structure Event where
  kind : EventKind
  plan : Plan
  day : Nat
  amount : Nat
  deriving DecidableEq, Repr

inductive Error where
  | alreadyStarted | notInTrial | notActive | notPastDue | graceNotOver | samePlan | alreadyCancelled
  deriving DecidableEq, Repr

structure Sub where
  status : Status
  plan : Plan
  graceUntil : Nat
  /-- Day the current paid period started. -/
  periodStart : Nat
  /-- Amount charged for the current period (refundable). -/
  lastCharge : Nat
  charged : Nat
  refunded : Nat
  deriving DecidableEq, Repr

def initial : Sub :=
  { status := .none, plan := .basic, graceUntil := 0, periodStart := 0, lastCharge := 0, charged := 0, refunded := 0 }

def decide (s : Sub) (c : Command) : Except Error (List Event) :=
  if s.status = .cancelled then .error .alreadyCancelled
  else if c.kind = .startTrial then
    if s.status = .none then .ok [{ kind := .trialStarted, plan := c.plan, day := c.day, amount := 0 }]
    else .error .alreadyStarted
  else if c.kind = .activate then
    if s.status = .trial then
      .ok [{ kind := .activated, plan := s.plan, day := c.day, amount := 0 },
           { kind := .charged, plan := s.plan, day := c.day, amount := price s.plan }]
    else .error .notInTrial
  else if c.kind = .paymentFailed then
    if s.status = .active then
      .ok [{ kind := .paymentFailed, plan := s.plan, day := c.day + graceDays, amount := 0 }]
    else .error .notActive
  else if c.kind = .paymentSucceeded then
    if s.status = .pastDue then
      .ok [{ kind := .charged, plan := s.plan, day := c.day, amount := price s.plan }]
    else .error .notPastDue
  else if c.kind = .expireGrace then
    if s.status = .pastDue then
      if s.graceUntil ≤ c.day then .ok [{ kind := .cancelled, plan := s.plan, day := c.day, amount := 0 }]
      else .error .graceNotOver
    else .error .notPastDue
  else if c.kind = .changePlan then
    if s.status = .active then
      if c.plan = s.plan then .error .samePlan
      else .ok [{ kind := .planChanged, plan := c.plan, day := c.day, amount := 0 }]
    else .error .notActive
  else
    if s.status = .active then
      .ok [{ kind := .cancelled, plan := s.plan, day := c.day, amount := 0 },
           { kind := .refunded, plan := s.plan, day := c.day,
             amount := prorate s.lastCharge (c.day - s.periodStart) }]
    else if s.status = .trial ∨ s.status = .pastDue then
      .ok [{ kind := .cancelled, plan := s.plan, day := c.day, amount := 0 }]
    else .error .notActive

def evolve (s : Sub) (e : Event) : Sub :=
  if e.kind = .trialStarted then { s with status := .trial, plan := e.plan }
  else if e.kind = .activated then { s with status := .active }
  else if e.kind = .charged then
    { s with status := .active, periodStart := e.day, lastCharge := e.amount, charged := s.charged + e.amount }
  else if e.kind = .paymentFailed then { s with status := .pastDue, graceUntil := e.day, lastCharge := 0 }
  else if e.kind = .planChanged then { s with plan := e.plan }
  else if e.kind = .cancelled then { s with status := .cancelled }
  else { s with refunded := s.refunded + e.amount, lastCharge := 0 }

def replay (h : List Event) : Sub := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider Sub Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

theorem cancelled_rejects (s : Sub) (c : Command) (h : s.status = .cancelled) :
    decide s c = .error .alreadyCancelled := by simp [decide, h]

theorem replay_append (h₁ h₂ : List Event) :
    replay (h₁ ++ h₂) = h₂.foldl evolve (replay h₁) := by
  simp [replay, List.foldl_append]

/-- A refund never exceeds what was paid for the period. -/
theorem prorate_le (paid used : Nat) : prorate paid used ≤ paid := by
  unfold prorate periodDays
  apply Nat.div_le_of_le_mul
  have : 30 - used ≤ 30 := Nat.sub_le 30 used
  calc paid * (30 - used) ≤ paid * 30 := Nat.mul_le_mul_left paid this
    _ = 30 * paid := Nat.mul_comm paid 30

/-- Money invariant: nothing is charged before activation, and refunds plus
the refundable amount never exceed what was charged. -/
def Inv (s : Sub) : Prop :=
  ((s.status = .none ∨ s.status = .trial) → s.charged = 0) ∧ s.refunded + s.lastCharge ≤ s.charged

theorem step_preserves : ∀ s c t, Inv s → decider.step s c = .ok t → Inv t :=
  -- proof recipe: docs/proof-recipe.md
  decider.step_preserves_of Inv fun ⟨st, pl, gu, ps, lc, ch, rf⟩ c evs hs hd => by
    have hp := prorate_le lc (c.day - ps)
    simp only [Inv, decider] at *
    by_cases hg : gu ≤ c.day <;> by_cases hpl : c.plan = pl <;>
    cases hk : c.kind <;> cases st <;>
      simp [decide, hk, hg, hpl] at hd <;> subst hd <;>
      simp [DataDecider.evolveAll, evolve] at * <;> omega

/-- Every valid history: no charge before activation, and total refunds
never exceed total charges. -/
theorem replay_safe {h : List Event} (hv : decider.Valid h) : Inv (replay h) := by
  rw [replay_eq]
  exact decider.replay_safe Inv (by simp [Inv, decider, initial]) step_preserves hv

theorem refunded_le_charged {h : List Event} (hv : decider.Valid h) :
    (replay h).refunded ≤ (replay h).charged := by
  have := (replay_safe hv).2; omega

theorem trial_uncharged {h : List Event} (hv : decider.Valid h)
    (ht : (replay h).status = .trial) : (replay h).charged = 0 :=
  (replay_safe hv).1 (Or.inr ht)

/-! ## Projection: net revenue (charges minus refunds) -/

def revenueStep (t : Int) (e : Event) : Int :=
  if e.kind = .charged then t + (e.amount : Int)
  else if e.kind = .refunded then t - (e.amount : Int)
  else t

def netRevenue (h : List Event) : Int := h.foldl (fun t e => revenueStep t e) 0

def revenueProjection : DataDecider.Projection Event Int := ⟨0, revenueStep⟩

theorem netRevenue_eq (h : List Event) : netRevenue h = revenueProjection.run h := rfl

/-! ## Abstraction for the abstract state graph (#85) -/

/-- The status is already a finite abstraction of the subscription. -/
def absState (s : Sub) : Status := s.status

/-- Bool view of the money invariant (restricts sampled states). -/
def isValid (s : Sub) : Bool :=
  Decidable.decide (s.refunded + s.lastCharge ≤ s.charged) &&
  (if s.status = .none ∨ s.status = .trial then Decidable.decide (s.charged = 0) else true)

theorem replay_isValid {h : List Event} (hv : decider.Valid h) : isValid (replay h) = true := by
  have ⟨h1, h2⟩ := replay_safe hv
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h2, ?_⟩
  split
  · rename_i hs; simpa using h1 hs
  · rfl

end Domain.Subscription
