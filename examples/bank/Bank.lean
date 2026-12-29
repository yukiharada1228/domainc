import DomainC.Model.DataDecider
/-!
# Bank: an event-sourced aggregate over data (ES Epic E06–E08)

Events and commands carry amounts (records with a kind enum, since
pattern matching on constructors with payload is not lowered yet). The
balance is an `Int`, so `0 ≤ balance` is a non-trivial invariant: it is
proved for every valid history via `DataDecider.replay_safe`. `decide`,
`evolve`, `replay`, the projection and the upcast are pure functions lowered
to IR and compiled.
-/
namespace Domain.Bank
open DomainC

inductive EventKind where | deposited | withdrawn | frozen
  deriving DecidableEq, Repr

structure Event where
  kind : EventKind
  amount : Nat
  deriving DecidableEq, Repr

inductive CommandKind where | deposit | withdraw | freeze
  deriving DecidableEq, Repr

structure Command where
  kind : CommandKind
  amount : Nat
  deriving DecidableEq, Repr

inductive Error where | insufficientFunds | accountFrozen | zeroAmount
  deriving DecidableEq, Repr

structure Account where
  balance : Int
  frozen : Bool
  deriving DecidableEq, Repr

def initial : Account := { balance := 0, frozen := false }

def decide (s : Account) (c : Command) : Except Error (List Event) :=
  if s.frozen = true then .error .accountFrozen
  else if c.kind = .freeze then .ok [{ kind := .frozen, amount := 0 }]
  else if c.amount = 0 then .error .zeroAmount
  else if c.kind = .deposit then .ok [{ kind := .deposited, amount := c.amount }]
  else if (c.amount : Int) ≤ s.balance then .ok [{ kind := .withdrawn, amount := c.amount }]
  else .error .insufficientFunds

def evolve (s : Account) (e : Event) : Account :=
  if e.kind = .deposited then { s with balance := s.balance + (e.amount : Int) }
  else if e.kind = .withdrawn then { s with balance := s.balance - (e.amount : Int) }
  else { s with frozen := true }

def replay (h : List Event) : Account := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider Account Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

/-- The non-trivial invariant: balances never go negative. -/
def Inv (s : Account) : Prop := 0 ≤ s.balance

theorem step_preserves (s : Account) (c : Command) (t : Account) (hs : Inv s)
    (h : decider.step s c = .ok t) : Inv t := by
  unfold Inv at *
  simp only [DataDecider.step, DataDecider.evolveAll, decider] at h
  unfold decide at h
  split at h
  · simp [Except.map] at h
  · split at h
    · simp [Except.map, DataDecider.evolveAll, List.foldl, evolve] at h; subst h; simpa using hs
    · split at h
      · simp [Except.map] at h
      · split at h
        · simp [Except.map, DataDecider.evolveAll, List.foldl, evolve] at h; subst h; (try simp); omega
        · split at h
          · rename_i hle; simp [Except.map, DataDecider.evolveAll, List.foldl, evolve] at h; subst h; (try simp); omega
          · simp [Except.map] at h

/-- Every valid history replays to a non-negative balance. -/
theorem replay_nonneg {h : List Event} (hv : decider.Valid h) : 0 ≤ (replay h).balance := by
  rw [replay_eq]
  exact decider.replay_safe Inv (by simp [Inv, decider, initial]) step_preserves hv

theorem frozen_rejects (s : Account) (c : Command) (hf : s.frozen = true) :
    decide s c = .error .accountFrozen := by simp [decide, hf]

theorem replay_append (h₁ h₂ : List Event) :
    replay (h₁ ++ h₂) = h₂.foldl evolve (replay h₁) := by
  simp [replay, List.foldl_append]

/-! ## Projection (E08): total deposited, a read model folded over events -/

def depositStep (t : Nat) (e : Event) : Nat := if e.kind = .deposited then t + e.amount else t

def totalDeposited (h : List Event) : Nat := h.foldl (fun t e => depositStep t e) 0

def depositsProjection : DataDecider.Projection Event Nat := ⟨0, depositStep⟩

theorem totalDeposited_eq (h : List Event) : totalDeposited h = depositsProjection.run h := rfl

theorem totalDeposited_append (h₁ h₂ : List Event) :
    totalDeposited (h₁ ++ h₂) = h₂.foldl depositStep (totalDeposited h₁) := by
  rw [totalDeposited_eq, totalDeposited_eq]; exact depositsProjection.run_append h₁ h₂

/-! ## Schema evolution (E07): v2 events carry a currency; v1 events upcast -/

inductive Currency where | jpy | usd
  deriving DecidableEq, Repr

structure EventV2 where
  kind : EventKind
  amount : Nat
  currency : Currency
  deriving DecidableEq, Repr

def upcast (e : Event) : EventV2 := { kind := e.kind, amount := e.amount, currency := .jpy }

def evolveV2 (s : Account) (e : EventV2) : Account :=
  if e.kind = .deposited then { s with balance := s.balance + (e.amount : Int) }
  else if e.kind = .withdrawn then { s with balance := s.balance - (e.amount : Int) }
  else { s with frozen := true }

def replayV2 (h : List EventV2) : Account := h.foldl (fun s e => evolveV2 s e) initial

def deciderV2 : DataDecider Account Command Error EventV2 :=
  ⟨initial, fun s c => (decide s c).map (·.map upcast), evolveV2⟩

/-- Replaying upcast v1 history with the v2 model gives the v1 state. -/
theorem upcast_compatible (h : List Event) : replayV2 (h.map upcast) = replay h := by
  have := DataDecider.upcast_replay decider deciderV2 upcast id rfl
    (fun s e => by simp [decider, deciderV2, evolve, evolveV2, upcast]) h
  simpa [replayV2, replay, DataDecider.replay, DataDecider.evolveAll, decider, deciderV2] using this

/-- Upcast validity (ADR-0062): a valid v1 history, upcast, is a valid v2
history, so the v2 model's theorems about valid histories cover v1 events read
through the upcast. -/
theorem upcast_valid (h : List Event) (hv : decider.Valid h) : deciderV2.Valid (h.map upcast) :=
  DataDecider.upcast_valid_of_commute decider deciderV2 upcast id rfl
    (fun s e => by simp [decider, deciderV2, evolve, evolveV2, upcast])
    (fun s c evs hd => by
      have hd' : decide s c = .ok evs := hd
      simp [deciderV2, hd', Except.map]) hv

/-! ## Abstraction for the abstract state graph (D21) -/

inductive AbsState where | frozen | empty | funded
  deriving DecidableEq, Repr

/-- Finite abstraction of the (infinite) account state. -/
def absState (a : Account) : AbsState :=
  if a.frozen = true then .frozen else if a.balance = 0 then .empty else .funded

/-- Bool view of the invariant; restricts the sampled states of the
abstract graph to states that satisfy it. -/
def isValid (a : Account) : Bool := Decidable.decide (0 ≤ a.balance)

/-- Every valid history replays to a state accepted by `isValid`. -/
theorem replay_isValid {h : List Event} (hv : decider.Valid h) : isValid (replay h) = true := by
  simpa [isValid] using replay_nonneg hv

theorem absState_frozen (a : Account) (h : a.frozen = true) : absState a = .frozen := by
  simp [absState, h]

end Domain.Bank
