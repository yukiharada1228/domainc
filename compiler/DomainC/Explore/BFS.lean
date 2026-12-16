import DomainC.Model.MachineData
/-!
# Finite reachability exploration (D12, plan §8)

Breadth-first search from the initial state over the extracted transition
table (successful rows only). Keeps a visited set and predecessor links, so
the first violating state found yields a **shortest** command sequence.
The search is bounded by `maxStates`; if the bound is hit before the
frontier is exhausted the result is `inconclusive` and nothing is claimed
about unexplored states. Exploration results are *not* proofs and are
reported separately from verification statuses.
-/
namespace DomainC.Explore

structure Step where
  state : String
  command : String
  next : String
  deriving Repr, BEq

inductive Outcome where
  /-- Every reachable state was visited; no violation. -/
  | complete
  /-- A violating state was reached; shortest path from the initial state. -/
  | counterexample (path : List Step)
  /-- The bound was reached before exploring everything. -/
  | inconclusive
  deriving Repr

structure Report where
  outcome : Outcome
  /-- States visited, in BFS order. -/
  visited : List String
  /-- All declared states (to contrast with `visited`). -/
  allStates : List String
  deriving Repr

def successors (d : MachineData) (s : String) : List (String × String) :=
  d.rows.filterMap fun (src, c, ok, t) => if src == s && ok then some (c, t) else none

/-- Reconstruct the path to `s` from predecessor links. -/
def pathTo (preds : List (String × Step)) : Nat → String → List Step
  | 0, _ => []
  | fuel + 1, s => match preds.lookup s with
    | some st => pathTo preds fuel st.state ++ [st]
    | none => []

/-- BFS with `bad` the set of invariant-violating states. -/
def bfs (d : MachineData) (bad : List String) (maxStates : Nat) : Report := Id.run do
  let mut visited : List String := [d.initial]
  let mut queue : List String := [d.initial]
  let mut preds : List (String × Step) := []
  if bad.contains d.initial then
    return { outcome := .counterexample [], visited, allStates := d.states }
  -- each iteration dequeues one state; at most |states| iterations
  for _ in [0:d.states.length + 1] do
    match queue with
    | [] => return { outcome := .complete, visited, allStates := d.states }
    | s :: rest =>
      queue := rest
      for (c, t) in successors d s do
        unless visited.contains t do
          if visited.length ≥ maxStates then
            return { outcome := .inconclusive, visited, allStates := d.states }
          visited := visited ++ [t]
          preds := (t, { state := s, command := c, next := t }) :: preds
          if bad.contains t then
            return { outcome := .counterexample (pathTo preds (visited.length + 1) t), visited, allStates := d.states }
          queue := queue ++ [t]
  return { outcome := if queue.isEmpty then .complete else .inconclusive, visited, allStates := d.states }

/-- Replay a path on the table: does it really lead from `initial` to the
claimed state? Returns the final state if every step is a table row. -/
def replayPath (d : MachineData) (path : List Step) : Option String :=
  path.foldl (fun acc st => acc.bind fun s =>
    if st.state == s && d.rows.any (fun (src, c, ok, t) => src == s && c == st.command && ok && t == st.next)
    then some st.next else none) (some d.initial)

end DomainC.Explore
