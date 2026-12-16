import DomainC.Model.Machine
/-!
# Rule DSL (D11, plan §5.1)

Each rule has a stable id, an input state, a command kind, a guard on the
command, and an outcome: `allow target events` or `deny error`. Rules are
**not** ordered: a (state, command) pair is handled by the unique applicable
rule; if none applies the system's `noRule` error is returned. Ambiguity is
excluded by a proof obligation (`Exclusive`) instead of implicit priority.

`step`, the transition relation `Rel` and the event function are all derived
from the same rule list, and `step_iff_rel` is proved once for every
exclusive rule system.
-/
namespace DomainC

inductive Outcome (S E Ev : Type) where
  | allow (target : S) (events : List Ev)
  | deny (error : E)

structure Rule (S C K E Ev : Type) where
  id : String
  src : S
  kind : K
  guard : C → Bool := fun _ => true
  outcome : Outcome S E Ev

structure RuleSystem where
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
  rules : List (Rule State Command Kind Error Event)

attribute [instance] RuleSystem.stateEnum RuleSystem.commandEnum RuleSystem.errorEnum
  RuleSystem.eventEnum RuleSystem.stateDecEq RuleSystem.kindDecEq RuleSystem.commandDecEq
  RuleSystem.errorDecEq

namespace RuleSystem
variable (R : RuleSystem)

abbrev R' := Rule R.State R.Command R.Kind R.Error R.Event

def applies (r : R.R') (s : R.State) (c : R.Command) : Bool :=
  decide (r.src = s) && decide (r.kind = R.kindOf c) && r.guard c

def applicable (s : R.State) (c : R.Command) : List R.R' :=
  R.rules.filter (R.applies · s c)

/-- The decider: next state and emitted events, or a typed error. -/
def decide (s : R.State) (c : R.Command) : Except R.Error (R.State × List R.Event) :=
  match R.applicable s c with
  | [r] => match r.outcome with
    | .allow t evs => .ok (t, evs)
    | .deny e => .error e
  | _ => .error R.noRule

def step (s : R.State) (c : R.Command) : Except R.Error R.State :=
  (R.decide s c).map Prod.fst

def events (s : R.State) (c : R.Command) : List R.Event :=
  match R.decide s c with
  | .ok (_, evs) => evs
  | .error _ => []

/-- The transition relation, defined from the rules (independently of `step`). -/
inductive Rel : R.State → R.Command → R.State → Prop
  | mk {s c t evs} (r : R.R') (mem : r ∈ R.rules) (app : R.applies r s c = true)
      (out : r.outcome = .allow t evs) : Rel s c t

/-- The relation including emitted events. -/
inductive RelE : R.State → R.Command → R.State → List R.Event → Prop
  | mk {s c t evs} (r : R.R') (mem : r ∈ R.rules) (app : R.applies r s c = true)
      (out : r.outcome = .allow t evs) : RelE s c t evs

/-- No (state, command) pair has two applicable rules. -/
def Exclusive : Prop := ∀ s c, (R.applicable s c).length ≤ 1

/-- Decidable check of `Exclusive` by enumeration. -/
def exclusiveB : Bool :=
  (FiniteEnum.all (α := R.State)).all fun s =>
    (FiniteEnum.all (α := R.Command)).all fun c => (R.applicable s c).length ≤ 1

theorem exclusive_of_B (h : R.exclusiveB = true) : R.Exclusive := by
  intro s c
  unfold exclusiveB at h
  simp only [List.all_eq_true] at h
  have := h s (FiniteEnum.complete s) c (FiniteEnum.complete c)
  simpa using this

/-- Soundness and completeness of the derived `step` w.r.t. the rule
relation, for every exclusive rule system. -/
theorem step_iff_rel (hex : R.Exclusive) (s : R.State) (c : R.Command) (t : R.State) :
    R.step s c = .ok t ↔ R.Rel s c t := by
  constructor
  · intro h
    unfold step decide at h
    split at h
    · rename_i r hr
      have hmem : r ∈ R.applicable s c := by rw [hr]; simp
      unfold applicable at hmem
      rw [List.mem_filter] at hmem
      split at h
      · rename_i t' evs hout
        simp [Except.map] at h
        subst h
        exact .mk r hmem.1 hmem.2 hout
      · simp [Except.map] at h
    · simp [Except.map] at h
  · intro ⟨r, mem, app, out⟩
    have hin : r ∈ R.applicable s c := by
      unfold applicable; rw [List.mem_filter]; exact ⟨mem, app⟩
    have hlen := hex s c
    have hone : R.applicable s c = [r] := by
      match hl : R.applicable s c with
      | [] => rw [hl] at hin; simp at hin
      | [x] => rw [hl] at hin; simp at hin; rw [hin]
      | _ :: _ :: _ => rw [hl] at hlen; simp at hlen
    unfold step decide
    rw [hone]
    simp [out, Except.map]

/-- The decider (target *and events*) is sound and complete for the rule
relation with events, for every exclusive rule system. -/
theorem decide_iff_relE (hex : R.Exclusive) (s : R.State) (c : R.Command) (t : R.State)
    (evs : List R.Event) : R.decide s c = .ok (t, evs) ↔ R.RelE s c t evs := by
  constructor
  · intro h
    unfold decide at h
    split at h
    · rename_i r hr
      have hmem : r ∈ R.applicable s c := by rw [hr]; simp
      unfold applicable at hmem
      rw [List.mem_filter] at hmem
      split at h
      · rename_i t' evs' hout
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact .mk r hmem.1 hmem.2 hout
      · simp at h
    · simp at h
  · intro ⟨r, mem, app, out⟩
    have hin : r ∈ R.applicable s c := by
      unfold applicable; rw [List.mem_filter]; exact ⟨mem, app⟩
    have hlen := hex s c
    have hone : R.applicable s c = [r] := by
      match hl : R.applicable s c with
      | [] => rw [hl] at hin; simp at hin
      | [x] => rw [hl] at hin; simp at hin; rw [hin]
      | _ :: _ :: _ => rw [hl] at hlen; simp at hlen
    unfold decide
    rw [hone]
    simp [out]

/-- If no rule applies, the result is the `noRule` error. -/
theorem no_rule (s : R.State) (c : R.Command) (h : R.applicable s c = []) :
    R.decide s c = .error R.noRule := by
  unfold decide; rw [h]

/-- The finite machine view (for tables, graphs and the existing backends).
Requires a proof that the rules are exclusive, so an ambiguous rule system
cannot be turned into anything that is generated (no implicit priority). -/
def toMachine (_hex : R.Exclusive) : Machine where
  stateName := R.stateName
  commandName := R.commandName
  errorName := R.errorName
  State := R.State
  Command := R.Command
  Error := R.Error
  initial := R.initial
  step := R.step
  eventName := R.eventName
  eventIdents := (FiniteEnum.all (α := R.Event)).map FiniteEnum.ident
  emitIdents := fun s c => (R.events s c).map FiniteEnum.ident

end RuleSystem
end DomainC
