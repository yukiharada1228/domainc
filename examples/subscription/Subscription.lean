import DomainC.Model.Runtime
/-!
# Subscription billing (dogfooding example, #78)

trial → active → pastDue → (active | cancelled), plan changes, and
cancellation with a prorated refund of the current period.

* Events are a variant (constructors with data, ADR-0034): a discriminated
  union in TypeScript. Commands stay a record with a `kind` enum.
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

inductive Event where
  | trialStarted (plan : Plan)
  | activated
  | charged (amount : Nat) (day : Nat)
  | paymentFailed (graceUntil : Nat)
  | planChanged (plan : Plan)
  | cancelled
  | refunded (amount : Nat)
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
    if s.status = .none then .ok [.trialStarted c.plan]
    else .error .alreadyStarted
  else if c.kind = .activate then
    if s.status = .trial then
      .ok [.activated, .charged (price s.plan) c.day]
    else .error .notInTrial
  else if c.kind = .paymentFailed then
    if s.status = .active then
      .ok [.paymentFailed (c.day + graceDays)]
    else .error .notActive
  else if c.kind = .paymentSucceeded then
    if s.status = .pastDue then
      .ok [.charged (price s.plan) c.day]
    else .error .notPastDue
  else if c.kind = .expireGrace then
    if s.status = .pastDue then
      if s.graceUntil ≤ c.day then .ok [.cancelled]
      else .error .graceNotOver
    else .error .notPastDue
  else if c.kind = .changePlan then
    if s.status = .active then
      if c.plan = s.plan then .error .samePlan
      else .ok [.planChanged c.plan]
    else .error .notActive
  else
    if s.status = .active then
      .ok [.cancelled, .refunded (prorate s.lastCharge (c.day - s.periodStart))]
    else if s.status = .trial ∨ s.status = .pastDue then
      .ok [.cancelled]
    else .error .notActive

def evolve (s : Sub) (e : Event) : Sub :=
  match e with
  | .trialStarted p => { s with status := .trial, plan := p }
  | .activated => { s with status := .active }
  | .charged a d => { s with status := .active, periodStart := d, lastCharge := a, charged := s.charged + a }
  | .paymentFailed g => { s with status := .pastDue, graceUntil := g, lastCharge := 0 }
  | .planChanged p => { s with plan := p }
  | .cancelled => { s with status := .cancelled }
  | .refunded a => { s with refunded := s.refunded + a, lastCharge := 0 }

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
  match e with
  | .charged a _ => t + (a : Int)
  | .refunded a => t - (a : Int)
  | _ => t

def netRevenue (h : List Event) : Int := h.foldl (fun t e => revenueStep t e) 0

def revenueProjection : DataDecider.Projection Event Int := ⟨0, revenueStep⟩

theorem netRevenue_eq (h : List Event) : netRevenue h = revenueProjection.run h := rfl

/-! ## Read model: billing summary, with its queries (ADR-0048)

A read model is a fold of the events, kept beside the write model (`Sub`).
`--arch clean` generates the query side from `billingInitial`, `billingStep`
and the queries; `billing_matches_state` proves that it agrees with the write
model on every history. -/

structure Billing where
  charged : Nat
  refunded : Nat
  /-- Number of charges. -/
  charges : Nat
  deriving DecidableEq, Repr

def billingInitial : Billing := { charged := 0, refunded := 0, charges := 0 }

def billingStep (b : Billing) (e : Event) : Billing :=
  match e with
  | .charged a _ => { b with charged := b.charged + a, charges := b.charges + 1 }
  | .refunded a => { b with refunded := b.refunded + a }
  | _ => b

def billingProjection : DataDecider.Projection Event Billing := ⟨billingInitial, billingStep⟩

/-- Query: charges minus refunds. -/
def billingNet (b : Billing) : Int := (b.charged : Int) - (b.refunded : Int)

/-- Query: whether a further refund of `amount` stays within what was charged. -/
def billingCovers (b : Billing) (amount : Nat) : Bool :=
  if b.refunded + amount ≤ b.charged then true else false

theorem billing_fold (h : List Event) (b : Billing) (s : Sub)
    (hc : b.charged = s.charged) (hr : b.refunded = s.refunded) :
    (h.foldl billingStep b).charged = (h.foldl evolve s).charged ∧
    (h.foldl billingStep b).refunded = (h.foldl evolve s).refunded := by
  induction h generalizing b s with
  | nil => exact ⟨hc, hr⟩
  | cons e h ih =>
    simp only [List.foldl_cons]
    apply ih
    · cases e <;> simp [billingStep, evolve, hc]
    · cases e <;> simp [billingStep, evolve, hr]

/-- The read model agrees with the write model on every history: the same
events give the same totals. -/
theorem billing_matches_state (h : List Event) :
    (billingProjection.run h).charged = (replay h).charged ∧
    (billingProjection.run h).refunded = (replay h).refunded :=
  billing_fold h billingInitial initial rfl rfl

/-- The read model never shows more refunds than charges (from the write
model's invariant). -/
theorem billing_refunded_le_charged {h : List Event} (hv : decider.Valid h) :
    (billingProjection.run h).refunded ≤ (billingProjection.run h).charged := by
  have ⟨hc, hr⟩ := billing_matches_state h
  have := refunded_le_charged hv
  omega

/-! ## The same properties in the generated application (ADR-0049)

`DomainC.Runtime` models the procedure `--arch clean` generates (load,
decide, conditional append; conditional save of the read model) with any
number of processes interleaved in any order, crashing at any moment, and
with the read model lost at any moment (ADR-0051). Instantiated here: the
theorems about the decider and about the read model hold for what is stored. -/

section Runtime
variable {Pid : Type} [DecidableEq Pid]

/-- However commands race and processes crash, the stored events satisfy the
money invariant. -/
theorem runtime_money_safe {s : Runtime.Sys Pid Event Billing}
    (r : Runtime.FReachable decider billingProjection s) : Inv (replay s.stream) := by
  rw [replay_eq]
  exact Runtime.freachable_safe Inv (by simp [Inv, decider, initial]) step_preserves r

/-- What a billing query reads never shows more refunds than charges, also
while the read model lags behind the events, after crashes, and while it is
being rebuilt. -/
theorem runtime_billing_refunded_le_charged {s : Runtime.Sys Pid Event Billing}
    (r : Runtime.FReachable decider billingProjection s) : s.rm.1.refunded ≤ s.rm.1.charged := by
  rw [(Runtime.freachable_read_model r).1]
  exact billing_refunded_le_charged (Runtime.freachable_read_model r).2

/-- After any crashes and losses of the read model, one undisturbed catch-up
gives a billing read model that agrees with the write model. -/
theorem runtime_billing_recovers {s : Runtime.Sys Pid Event Billing}
    (r : Runtime.FReachable decider billingProjection s) (i : Pid) :
    ∃ s₁ s₂ s₃, Runtime.Step decider billingProjection s s₁ ∧ Runtime.Step decider billingProjection s₁ s₂ ∧
      Runtime.Step decider billingProjection s₂ s₃ ∧ s₃.stream = s.stream ∧
      s₃.rm.1.charged = (replay s.stream).charged ∧ s₃.rm.1.refunded = (replay s.stream).refunded := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, hs, _, hm⟩ := Runtime.recover r i
  exact ⟨s₁, s₂, s₃, h₁, h₂, h₃, hs, by rw [hm]; exact (billing_matches_state s.stream).1,
    by rw [hm]; exact (billing_matches_state s.stream).2⟩

/-- However the read model store is damaged (ADR-0054), the stored events
still satisfy the money invariant: the write side does not depend on it. -/
theorem runtime_money_safe_despite_read_model_damage {s : Runtime.Sys Pid Event Billing}
    (r : Runtime.CReachable decider billingProjection s) : Inv (replay s.stream) := by
  rw [replay_eq]
  exact Runtime.creachable_safe Inv (by simp [Inv, decider, initial]) step_preserves r

end Runtime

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
