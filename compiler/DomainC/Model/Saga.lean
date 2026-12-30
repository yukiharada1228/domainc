import DomainC.Model.DataDecider
/-!
# Sagas as pure process managers (ADR-0067, stage 1)

A saga coordinates several aggregates. It is written like an aggregate: a
pure function that takes one input (an event of a participant, the result
of a command it sent, or an outside fact such as a timeout) and returns its
new state and the commands to send. Time is an input; `react` never asks
anything outside.

This module gives the shape (`Saga`), the configurations a saga can reach
when inputs arrive in any order the runner allows (`Reachable`), and the
obligations of ADR-0067 §3 as propositions:

| obligation | proposition |
|---|---|
| `saga.terminates` | `Saga.Terminates` |
| `saga.compensates` | `Saga.Compensates` |
| `saga.compensation_accepted` | `DataDecider.CompensationAccepted` (one per participant and compensated command) |
| `saga.net_effect` | a theorem of the user's own about the participants (no generic form) |

Stage 1 neither generates code nor models the runtime (stages 2 and 3).
-/
namespace DomainC

/-- A saga over states `S`, inputs `In` and commands `Cmd`. `Cmd` names the
target aggregate and its command (a variant written by the user). -/
structure Saga (S In Cmd : Type) where
  initial : S
  /-- Take one input: the new state and the commands to send. -/
  react : S → In → S × List Cmd
  /-- The business outcome is decided (completed, or given up). Results of
  commands still in flight may arrive later; `Compensates` requires the
  saga to compensate those too. -/
  terminal : S → Bool
  /-- Ended without giving up. Only meaningful in terminal states. -/
  completed : S → Bool
  /-- When the input is the result of a command the saga sent: that command
  and whether it was accepted. `none` for participant events and outside
  facts. -/
  replyTo : In → Option (Cmd × Bool)
  /-- The command that undoes a command, if it has one. -/
  compensation : Cmd → Option Cmd

namespace Saga
variable {S In Cmd : Type} [DecidableEq Cmd] (G : Saga S In Cmd)

/-- What the runner knows about one saga instance. -/
structure Config (S Cmd : Type) where
  state : S
  /-- Sent, no result yet. -/
  outstanding : List Cmd
  /-- Every command sent so far, in order. -/
  issued : List Cmd
  /-- Commands whose result was "accepted", in order of the results. -/
  accepted : List Cmd

def start : Config S Cmd := ⟨G.initial, [], [], []⟩

/-- An input the runner can deliver: a result only for a command that is
outstanding (each command gets at most one result). Participant events and
outside facts can arrive at any time. -/
def Admissible (cfg : Config S Cmd) (i : In) : Prop :=
  match G.replyTo i with
  | none => True
  | some (c, _) => c ∈ cfg.outstanding

/-- Deliver one input. -/
def feed (cfg : Config S Cmd) (i : In) : Config S Cmd :=
  let r := G.react cfg.state i
  match G.replyTo i with
  | none => ⟨r.1, cfg.outstanding ++ r.2, cfg.issued ++ r.2, cfg.accepted⟩
  | some (c, ok) =>
    ⟨r.1, cfg.outstanding.erase c ++ r.2, cfg.issued ++ r.2, if ok then cfg.accepted ++ [c] else cfg.accepted⟩

/-- A sequence of admissible inputs from one configuration to another. -/
inductive Runs : Config S Cmd → List In → Config S Cmd → Prop
  | nil (cfg : Config S Cmd) : Runs cfg [] cfg
  | cons {cfg cfg' : Config S Cmd} {i : In} {is : List In} :
      G.Admissible cfg i → Runs (G.feed cfg i) is cfg' → Runs cfg (i :: is) cfg'

/-- Configurations reached from the start by admissible inputs, in any
order: results arrive late, after a timeout, or after the saga has given up. -/
inductive Reachable : Config S Cmd → Prop
  | start : Reachable G.start
  | feed {cfg : Config S Cmd} (i : In) : Reachable cfg → G.Admissible cfg i → Reachable (G.feed cfg i)

/-- `saga.terminates`: from every reachable configuration, some admissible
inputs lead to a terminal state (there is no dead end). Not liveness: the
inputs need not arrive. -/
def Terminates : Prop :=
  ∀ cfg, G.Reachable cfg → ∃ is cfg', G.Runs cfg is cfg' ∧ G.terminal cfg'.state = true

/-- `saga.compensates`: whenever the saga has given up (terminal, not
completed), every accepted command that has a compensation has had its
compensation sent. This includes results that arrive after giving up. -/
def Compensates : Prop :=
  ∀ cfg, G.Reachable cfg → G.terminal cfg.state = true → G.completed cfg.state = false →
    ∀ c ∈ cfg.accepted, ∀ k, G.compensation c = some k → k ∈ cfg.issued

theorem Runs.reachable {cfg cfg' : Config S Cmd} {is : List In} (h : G.Runs cfg is cfg') (r : G.Reachable cfg) :
    G.Reachable cfg' := by
  induction h with
  | nil => exact r
  | cons ha _ ih => exact ih (.feed _ r ha)

/-- Reachable configurations satisfy every property that holds at the start
and survives each admissible input. -/
theorem Reachable.induct {P : Config S Cmd → Prop} (h0 : P G.start)
    (step : ∀ cfg i, G.Reachable cfg → P cfg → G.Admissible cfg i → P (G.feed cfg i))
    {cfg : Config S Cmd} (r : G.Reachable cfg) : P cfg := by
  induction r with
  | start => exact h0
  | feed i r ha ih => exact step _ i r ih ha

/-- `feed` when the input is not a result. -/
theorem feed_none {cfg : Config S Cmd} {i : In} (h : G.replyTo i = none) :
    G.feed cfg i = ⟨(G.react cfg.state i).1, cfg.outstanding ++ (G.react cfg.state i).2,
      cfg.issued ++ (G.react cfg.state i).2, cfg.accepted⟩ := by
  simp [feed, h]

/-- `feed` when the input is the result of `c`. -/
theorem feed_some {cfg : Config S Cmd} {i : In} {c : Cmd} {ok : Bool} (h : G.replyTo i = some (c, ok)) :
    G.feed cfg i = ⟨(G.react cfg.state i).1, cfg.outstanding.erase c ++ (G.react cfg.state i).2,
      cfg.issued ++ (G.react cfg.state i).2, if ok then cfg.accepted ++ [c] else cfg.accepted⟩ := by
  simp [feed, h]

/-- Sent commands stay sent. -/
theorem issued_feed (cfg : Config S Cmd) (i : In) : cfg.issued <+: (G.feed cfg i).issued := by
  unfold feed
  split <;> exact List.prefix_append _ _

end Saga

namespace DataDecider
variable {S C E Ev : Type} (D : DataDecider S C E Ev)

/-- `h'` is what other processes appended after `h`, using only commands
that satisfy `Allowed`. -/
inductive Interleaved (Allowed : C → Prop) (h : List Ev) : List Ev → Prop
  | nil : Interleaved Allowed h []
  | snoc {h' : List Ev} (c : C) (evs : List Ev) :
      Allowed c → Interleaved Allowed h h' → D.decide (D.replay (h ++ h')) c = .ok evs →
      Interleaved Allowed h (h' ++ evs)

/-- `saga.compensation_accepted` for one participant: after `fwd` was
accepted on a valid history, `comp` is accepted, whatever other processes
appended in between with commands satisfying `Allowed`. `Allowed` is the
assumption about interference (for example, nobody else releases this
reservation); it is part of the claim, and the saga's design must keep it
true (a semantic lock, ADR-0067). -/
def CompensationAccepted (fwd comp : C) (Allowed : C → Prop) : Prop :=
  ∀ h evs h', D.Valid h → D.decide (D.replay h) fwd = .ok evs → D.Interleaved Allowed (h ++ evs) h' →
    ∃ evs', D.decide (D.replay (h ++ evs ++ h')) comp = .ok evs'

/-- `CompensationAccepted` from a property of states: `fwd` establishes it,
allowed commands keep it, and it makes `comp` accepted. -/
theorem compensationAccepted_of {fwd comp : C} {Allowed : C → Prop} (Holds : S → Prop)
    (hfwd : ∀ s evs, D.decide s fwd = .ok evs → Holds (D.evolveAll s evs))
    (hkeep : ∀ s c evs, Holds s → Allowed c → D.decide s c = .ok evs → Holds (D.evolveAll s evs))
    (hcomp : ∀ s, Holds s → ∃ evs, D.decide s comp = .ok evs) :
    D.CompensationAccepted fwd comp Allowed := by
  intro h evs h' _ hd hi
  apply hcomp
  have base : Holds (D.replay (h ++ evs)) := by rw [replay_append]; exact hfwd _ _ hd
  induction hi with
  | nil => simpa using base
  | snoc c evs' ha _ hdc ih =>
    rw [← List.append_assoc, replay_append]
    exact hkeep _ c evs' ih ha hdc

end DataDecider
end DomainC
