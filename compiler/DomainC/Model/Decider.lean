import DomainC.Model.Rules
/-!
# Decider (ES Epic, ADR-0018)

The canonical event-sourcing form: rules decide which events a command
emits (or deny it with a typed error); state changes only through
`evolve : State → Event → State`. A rule never names its target state: the
target is *derived* as `events.foldl evolve src`, so there is no second
specification of the transition. Converting to a `RuleSystem` reuses the
derived `step`, relation, `step_iff_rel`, tables and backends.
-/
namespace DomainC

inductive DOutcome (E Ev : Type) where
  | emit (events : List Ev)
  | deny (error : E)

structure DRule (S C K E Ev : Type) where
  id : String
  src : S
  kind : K
  guard : C → Bool := fun _ => true
  outcome : DOutcome E Ev

structure DeciderSystem where
  stateName : String
  commandName : String
  errorName : String
  eventName : String
  State : Type
  Command : Type
  Kind : Type
  Error : Type
  Event : Type
  [stateEnum : FiniteEnum State]
  [commandEnum : FiniteEnum Command]
  [errorEnum : FiniteEnum Error]
  [eventEnum : FiniteEnum Event]
  [stateDecEq : DecidableEq State]
  [kindDecEq : DecidableEq Kind]
  [commandDecEq : DecidableEq Command]
  [errorDecEq : DecidableEq Error]
  kindOf : Command → Kind
  initial : State
  noRule : Error
  evolve : State → Event → State
  rules : List (DRule State Command Kind Error Event)

attribute [instance] DeciderSystem.stateEnum DeciderSystem.commandEnum DeciderSystem.errorEnum
  DeciderSystem.eventEnum DeciderSystem.stateDecEq DeciderSystem.kindDecEq
  DeciderSystem.commandDecEq DeciderSystem.errorDecEq

namespace DeciderSystem
variable (D : DeciderSystem)

/-- Apply a list of events to a state. -/
def evolveAll (s : D.State) (evs : List D.Event) : D.State := evs.foldl D.evolve s

/-- Rebuild the state from the full event history. -/
def replay (h : List D.Event) : D.State := D.evolveAll D.initial h

def toRule (r : DRule D.State D.Command D.Kind D.Error D.Event) :
    Rule D.State D.Command D.Kind D.Error D.Event :=
  { id := r.id, src := r.src, kind := r.kind, guard := r.guard,
    outcome := match r.outcome with
      | .emit evs => .allow (D.evolveAll r.src evs) evs
      | .deny e => .deny e }

/-- The rule system whose targets are derived from `evolve`. -/
def toRuleSystem : RuleSystem where
  stateName := D.stateName
  commandName := D.commandName
  errorName := D.errorName
  eventName := D.eventName
  State := D.State
  Command := D.Command
  Kind := D.Kind
  Error := D.Error
  Event := D.Event
  kindOf := D.kindOf
  initial := D.initial
  noRule := D.noRule
  rules := D.rules.map D.toRule

/-- The decider proper: events emitted by a command, or a typed error. -/
def decideEvents (s : D.State) (c : D.Command) : Except D.Error (List D.Event) :=
  (D.toRuleSystem.decide s c).map Prod.snd

def step (s : D.State) (c : D.Command) : Except D.Error D.State := D.toRuleSystem.step s c

/-! ## Generic theorems -/

/-- decide/evolve consistency: the derived next state is exactly the fold
of the emitted events over the current state. -/
theorem decide_consistent (s : D.State) (c : D.Command) (t : D.State) (evs : List D.Event)
    (h : D.toRuleSystem.decide s c = .ok (t, evs)) : t = D.evolveAll s evs := by
  unfold RuleSystem.decide at h
  split at h
  · rename_i r hr
    have hmem : r ∈ D.toRuleSystem.applicable s c := by rw [hr]; simp
    unfold RuleSystem.applicable at hmem
    rw [List.mem_filter] at hmem
    obtain ⟨hin, happ⟩ := hmem
    -- the rule came from some DRule via `toRule`
    simp only [toRuleSystem, List.mem_map] at hin
    obtain ⟨dr, _, rfl⟩ := hin
    have hsrc : dr.src = s := by
      simp [RuleSystem.applies, toRuleSystem, toRule] at happ
      exact happ.1.1
    cases ho : dr.outcome with
    | emit evs' =>
      simp [toRule, ho] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hsrc]
    | deny e => simp [toRule, ho] at h
  · simp at h

/-- `step` is the fold of the decided events (the Decider law). -/
theorem step_eq_fold (s : D.State) (c : D.Command) :
    D.step s c = (D.decideEvents s c).map (D.evolveAll s) := by
  unfold step decideEvents RuleSystem.step
  cases h : D.toRuleSystem.decide s c with
  | error e => simp [Except.map]
  | ok p =>
    obtain ⟨t, evs⟩ := p
    have := D.decide_consistent s c t evs h
    simp [Except.map, this]

/-- Replay composition: replaying a concatenation equals continuing from
the replayed prefix. -/
theorem replay_append (h₁ h₂ : List D.Event) :
    D.replay (h₁ ++ h₂) = D.evolveAll (D.replay h₁) h₂ := by
  simp [replay, evolveAll, List.foldl_append]

/-- Valid histories: produced by successive successful decisions starting
from the initial state. Arbitrary event lists are NOT assumed valid. -/
inductive Valid : List D.Event → Prop
  | nil : Valid []
  | snoc {h : List D.Event} (c : D.Command) (evs : List D.Event) :
      Valid h → D.decideEvents (D.replay h) c = .ok evs → Valid (h ++ evs)

/-- Replay safety: if `Inv` holds initially and is preserved by every
successful step, then every valid history replays to a state satisfying it. -/
theorem replay_safe (Inv : D.State → Prop) (h0 : Inv D.initial)
    (pres : ∀ s c t, Inv s → D.step s c = .ok t → Inv t)
    {h : List D.Event} (hv : D.Valid h) : Inv (D.replay h) := by
  induction hv with
  | nil => simpa [replay, evolveAll] using h0
  | snoc c evs _ hdec ih =>
    rw [replay_append]
    apply pres _ c _ ih
    rw [step_eq_fold, hdec]
    rfl

/-- Every state reachable by valid histories is reachable by `step`s, and
the replayed state after a valid history equals stepping the commands. -/
theorem valid_snoc_step {h : List D.Event} (c : D.Command) (evs : List D.Event)
    (hdec : D.decideEvents (D.replay h) c = .ok evs) :
    D.step (D.replay h) c = .ok (D.replay (h ++ evs)) := by
  rw [step_eq_fold, hdec, replay_append]
  rfl

/-- The machine view (requires exclusivity), carrying the `evolve` table. -/
def toMachine (hex : D.toRuleSystem.Exclusive) : Machine :=
  { D.toRuleSystem.toMachine hex with
    evolveIdents := (FiniteEnum.all (α := D.State)).flatMap fun s =>
      (FiniteEnum.all (α := D.Event)).map fun e =>
        (FiniteEnum.ident s, FiniteEnum.ident e, FiniteEnum.ident (D.evolve s e)) }

/-- The generated machine's step is the decider's step. -/
theorem toMachine_step (hex : D.toRuleSystem.Exclusive) (s : D.State) (c : D.Command) :
    (D.toMachine hex).step s c = D.step s c := rfl

end DeciderSystem
end DomainC
