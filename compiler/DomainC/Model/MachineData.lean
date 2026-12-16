import DomainC.Model.Machine
/-!
# Plain data view of a finite machine

`Machine.toData` turns a machine into strings and lists only. The worker
obtains this value by *reducing* `Machine.toData` (definitional unfolding in
the audited `.olean` environment, see `DomainC.Verification.Extract`), so
emitted artifacts follow the kernel definitions that were audited — never
values compiled into the worker binary (#46).
-/
namespace DomainC

structure MachineData where
  stateName : String
  commandName : String
  errorName : String
  states : List String
  commands : List String
  errors : List String
  initial : String
  /-- (state, command, ok?, target state or error), table order. -/
  rows : List (String × String × Bool × String)
  /-- Event type name and identifiers (empty: no events). -/
  eventName : String := "Event"
  events : List String := []
  /-- Events emitted per row (same order as `rows`). -/
  rowEvents : List (List String) := []
  /-- `evolve` table for decider systems: (state, event, next state). -/
  evolveRows : List (String × String × String) := []
  deriving BEq, Repr, Inhabited

def Machine.toData (M : Machine) : MachineData where
  stateName := M.stateName
  commandName := M.commandName
  errorName := M.errorName
  states := (FiniteEnum.all (α := M.State)).map FiniteEnum.ident
  commands := (FiniteEnum.all (α := M.Command)).map FiniteEnum.ident
  errors := (FiniteEnum.all (α := M.Error)).map FiniteEnum.ident
  initial := FiniteEnum.ident M.initial
  rows := M.table.map fun r => match r.result with
    | .ok s => (FiniteEnum.ident r.src, FiniteEnum.ident r.cmd, true, FiniteEnum.ident s)
    | .error e => (FiniteEnum.ident r.src, FiniteEnum.ident r.cmd, false, FiniteEnum.ident e)
  eventName := M.eventName
  events := M.eventIdents
  rowEvents := M.table.map fun r => M.emitIdents r.src r.cmd
  evolveRows := M.evolveIdents

/-- Identifiers of the states rejected by a Boolean invariant checker
(evaluated by kernel reduction in the worker for exploration, D12). -/
def Machine.badStates (M : Machine) (ok : M.State → Bool) : List String :=
  ((FiniteEnum.all (α := M.State)).filter fun s => !ok s).map FiniteEnum.ident

/-- `rows` has exactly one entry per (state, command) pair, in order. -/
theorem Machine.toData_rows_length (M : Machine) :
    M.toData.rows.length = (FiniteEnum.all (α := M.State)).length * (FiniteEnum.all (α := M.Command)).length := by
  simp [Machine.toData, Machine.table_length]

end DomainC
