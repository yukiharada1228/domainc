import DomainC.Model.Finite
/-!
# Finite state machines (P1 vertical slice)

A `Machine` bundles finite state/command/error types with a total, pure
`step` function. The transition table is *derived* by evaluating `step` on
every (state, command) pair, so there is a single source of truth.
-/
namespace DomainC

structure Machine where
  /-- Type name of the state enum in generated code. -/
  stateName : String
  commandName : String
  errorName : String
  State : Type
  Command : Type
  Error : Type
  [stateEnum : FiniteEnum State]
  [commandEnum : FiniteEnum Command]
  [errorEnum : FiniteEnum Error]
  [stateDecEq : DecidableEq State]
  [commandDecEq : DecidableEq Command]
  [errorDecEq : DecidableEq Error]
  initial : State
  step : State → Command → Except Error State
  /-- Optional events (rule systems, D11): type name, identifiers and the
  identifiers emitted by each successful step. -/
  eventName : String := "Event"
  eventIdents : List String := []
  emitIdents : State → Command → List String := fun _ _ => []
  /-- Decider systems (ES Epic): `evolve` as a table of
  (state, event, next state) identifiers; empty otherwise. -/
  evolveIdents : List (String × String × String) := []

attribute [instance] Machine.stateEnum Machine.commandEnum Machine.errorEnum
  Machine.stateDecEq Machine.commandDecEq Machine.errorDecEq

namespace Machine
variable (M : Machine)

/-- One row of the transition table. -/
structure Row where
  src : M.State
  cmd : M.Command
  result : Except M.Error M.State

/-- The derived transition table: `step` evaluated on every pair, in
state-major then command order. -/
def table : List M.Row :=
  (FiniteEnum.all (α := M.State)).flatMap fun s =>
    (FiniteEnum.all (α := M.Command)).map fun c => ⟨s, c, M.step s c⟩

/-- The transition relation induced by `step`. -/
def Transition (s : M.State) (c : M.Command) (s' : M.State) : Prop :=
  M.step s c = .ok s'

/-- Soundness and completeness of `step` w.r.t. the relation. -/
theorem step_iff_transition (s : M.State) (c : M.Command) (s' : M.State) :
    M.step s c = .ok s' ↔ M.Transition s c s' := Iff.rfl

/-- Successful transitions are deterministic. -/
theorem transition_deterministic {s : M.State} {c : M.Command} {s₁ s₂ : M.State}
    (h₁ : M.Transition s c s₁) (h₂ : M.Transition s c s₂) : s₁ = s₂ := by
  unfold Transition at h₁ h₂
  rw [h₁] at h₂
  cases h₂; rfl

/-- Every (state, command) pair has a row in the table with the result of `step`. -/
theorem table_complete (s : M.State) (c : M.Command) :
    (⟨s, c, M.step s c⟩ : M.Row) ∈ M.table := by
  unfold table
  rw [List.mem_flatMap]
  exact ⟨s, FiniteEnum.complete s, List.mem_map.mpr ⟨c, FiniteEnum.complete c, rfl⟩⟩

/-- Every row in the table agrees with `step`. -/
theorem table_sound (r : M.Row) (h : r ∈ M.table) : r.result = M.step r.src r.cmd := by
  unfold table at h
  rw [List.mem_flatMap] at h
  obtain ⟨s, _, hs⟩ := h
  rw [List.mem_map] at hs
  obtain ⟨c, _, rfl⟩ := hs
  rfl

theorem table_length :
    M.table.length = (FiniteEnum.all (α := M.State)).length * (FiniteEnum.all (α := M.Command)).length := by
  unfold table
  generalize (FiniteEnum.all (α := M.State)) = ss
  induction ss with
  | nil => simp
  | cons s ss ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

def isOk : Except M.Error M.State → Bool
  | .ok _ => true
  | .error _ => false

def successCount : Nat := (M.table.filter fun r => M.isOk r.result).length

/-- A state is terminal when no command succeeds from it. -/
def isTerminal (s : M.State) : Bool :=
  (FiniteEnum.all (α := M.Command)).all fun c => !M.isOk (M.step s c)

end Machine
end DomainC
