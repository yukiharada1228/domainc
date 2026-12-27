import DomainC.Model.Runtime
import DomainC.TestGen
import DomainC.Backend.CleanArch
/-!
# Traces of the runtime model, for comparison with the generated layers (ADR-0050)

`DomainC.Runtime.exec` (the model of the procedure `--arch clean` generates,
proved to refine `Runtime.Step`) is run here on the IR evaluator: the decider
and the projections are the entry's lowered definitions, evaluated on JSON
values. The traces interleave two processes; every step records what the
stores must then contain. A harness replays the same steps against the
generated TypeScript / Python and compares.

Expected values are in the plain JSON of the generated controller and
presenter, so the same file serves both languages.
-/
namespace DomainC.RuntimeGen
open Lean DomainC DomainC.IR DomainC.Backend

/-- The entry's decider on JSON values (the IR evaluator). An evaluation
failure cannot be a domain result; it is recorded in `bad`-free form here and
detected by `check` below. -/
def decider (dec evo : Def) (ini : Json) : DataDecider Json Json Json (Json) :=
  { initial := ini
    decide := fun s c => match dec.evalJson (Json.arr #[s, c]) with
      | .ok r => match r.getObjValAs? String "_tag", r.getObjValAs? (Array Json) "value" with
        | .ok "Ok", .ok evs => .ok evs.toList
        | _, _ => .error ((r.getObjVal? "error").toOption.getD Json.null)
      | .error m => .error (Json.str ("evaluation failed: " ++ m))
    evolve := fun s e => (evo.evalJson (Json.arr #[s, e])).toOption.getD s }

def projection (ini : Json) (app : Def) : DataDecider.Projection Json Json :=
  { initial := ini, apply := fun m e => (app.evalJson (Json.arr #[m, e])).toOption.getD m }

structure Step where
  op : String
  proc : Nat
  /-- For a command: the value (fixture format). -/
  command : Option Json := none
  /-- For a command: its command id, if it carries one (ADR-0052). -/
  commandId : Option String := none
  /-- For a delivery: which recorded append's notification arrives (ADR-0053). -/
  message : Option Nat := none
  /-- For damage to the stored read model: which kind (ADR-0058). -/
  damage : Nat := 0
  /-- For a command of the tail: its value is chosen when the step is reached
  (one the process's copy of the stream accepts, if the pool has one). -/
  pick : Bool := false

/-- What the generated Projector does when it is asked to bring a read model
up to date from what the process holds: the model's `save`, unless nothing is
pending (the process's copy of the stream is no longer than its snapshot's
position), in which case it saves nothing. In the states the model reaches
without damage the two are the same: such a save writes back the snapshot the
store already holds. They differ only when the process holds a snapshot of a
damaged read model (ADR-0058); the generated code then leaves the store alone,
which is a step fewer of the model. The outcome is the model's either way. -/
def save (D : DataDecider Json Json Json Json) (P : DataDecider.Projection Json Json) (s : Runtime.ISys String Nat Json Json)
    (i : Nat) : Runtime.ISys String Nat Json Json × Runtime.Outcome :=
  let r := Runtime.iexec D P s (.other (.save i))
  if (s.sys.procs i).known.length > (s.sys.procs i).snap.2 then r else (s, r.2)

/-- ADR-0058: a damaged read model, in four ways. The position claims the end
of the stream (catching up finds nothing to do); the model is wrong at the
stored position; the position is back at 0 with the model kept (catching up
would apply every event again); the position is beyond the stream. -/
def damaged (P : DataDecider.Projection Json Json) (s : Runtime.Sys Nat Json Json) (kind : Nat) : Json × Nat :=
  match kind % 4 with
  | 0 => (P.initial, s.stream.length)
  | 1 => (P.initial, s.rm.2)
  | 2 => (s.rm.1, 0)
  | _ => (s.rm.1, s.stream.length + 3)

/-- ADR-0058: what every trace ends with when there are read models. The
stored read models are damaged; process 1 reads them and tries to catch up
(which does not repair them); process 0 rebuilds; process 1, still holding
what it read, saves again (nothing is pending for it: nothing happens);
process 1 rebuilds. -/
def rebuildTail (seed : Nat) : List Step :=
  [{ op := "damageReadModel", proc := 0, damage := seed }, { op := "readSnap", proc := 1 }, { op := "readStream", proc := 1 },
   { op := "save", proc := 1 }, { op := "rebuild", proc := 0 }, { op := "save", proc := 1 }, { op := "rebuild", proc := 1 }]

/-- ADR-0059: what follows `rebuildTail`. The stored read models are damaged
so that their position is the end of the stream; process 1 reads them;
process 0 rebuilds and then appends (a command its copy accepts); process 1
reads the stream and saves. Its snapshot is at the stored position, but of
the generation before the rebuild: the save is refused. Process 1 reads the
read models again and saves: accepted. -/
def staleTail : List Step :=
  [{ op := "damageReadModel", proc := 0, damage := 0 }, { op := "readSnap", proc := 1 }, { op := "rebuild", proc := 0 },
   { op := "command", proc := 0, pick := true }, { op := "readStream", proc := 1 }, { op := "save", proc := 1 },
   { op := "readSnap", proc := 1 }, { op := "save", proc := 1 }]

/-- Pseudo-random actions of `nProc` processes; commands are drawn from
`pool`, preferring one the process's copy of the stream accepts. -/
def chooseSteps (D : DataDecider Json Json Json Json) (pool : Array Json) (seed nProc len : Nat)
    (deliveries : Bool) : List Step := Id.run do
  let P : DataDecider.Projection Json Json := { initial := Json.null, apply := fun m _ => m }
  let mut s : Runtime.ISys String Nat Json Json := ⟨Runtime.init P, []⟩
  let mut out : List Step := []
  -- commands sent with an id so far (a later step may send one of them again)
  let mut sent : Array (String × Json) := #[]
  -- ADR-0055: how many recorded appends the dispatcher (process `nProc`) has processed
  let mut cp : Nat := 0
  for k in [0:len] do
    let r := (TestGen.mix64 (UInt64.ofNat (seed * 7919 + k * 104729 + 1))).toNat
    let i := (r / 100) % nProc
    let pick := r % 100
    -- ADR-0051: now and then a process crashes, or the read model is lost
    if pick ≥ 97 then
      out := out ++ [{ op := "loseReadModel", proc := i }]
      s := (Runtime.iexec D P s (.other .loseReadModel)).1
    else if pick ≥ 91 then
      out := out ++ [{ op := "crash", proc := i }]
      s := (Runtime.iexec D P s (.other (.crash i))).1
    else if pick < 22 then
      out := out ++ [{ op := "readStream", proc := i }]
      s := (Runtime.iexec D P s (.other (.readStream i))).1
    else if pick < 66 && pool.size > 0 then
      let start := (r / 10000) % pool.size
      let state := D.replay (s.sys.procs i).known
      -- three times in four: a command the copy accepts, if the pool has one
      let wantOk := (r / 1000000) % 4 != 0
      let mut c := pool[start]!
      if wantOk then
        for d in [0:pool.size] do
          let cand := pool[(start + d) % pool.size]!
          if (D.decide state cand).toOption.isSome then
            c := cand
            break
      -- ADR-0052: half of the commands carry an id; one in three of those is an
      -- earlier command sent again (by any process), with its id
      let mode := (r / 100000000) % 6
      let mut k : Option String := none
      if mode < 3 then
        if mode == 0 && sent.size > 0 then
          let (k0, c0) := sent[(r / 1000000000) % sent.size]!
          k := some k0
          c := c0
        else
          let fresh := s!"c{sent.size}"
          k := some fresh
          sent := sent.push (fresh, c)
      out := out ++ [{ op := "command", proc := i, command := some c, commandId := k }]
      let (s', o) := Runtime.iexec D P s (.command i k c)
      -- the generated use case updates the read models right after an accepted
      -- append, and catches them up when it answers a duplicate
      s := if o == .accepted || o == .duplicate then (save D P s' i).1 else s'
    else if pick < 82 then
      out := out ++ [{ op := "readSnap", proc := i }]
      s := (Runtime.iexec D P s (.other (.readSnap i))).1
    else if (pick == 82 || pick == 83) && deliveries then
      -- ADR-0055: a round of the dispatcher: if there are appends after its
      -- checkpoint it catches the read models up (reading fresh), else nothing
      out := out ++ [{ op := "dispatch", proc := nProc }]
      if s.log.length > cp then
        s := (Runtime.iexec D P s (.other (.readSnap nProc))).1
        s := (Runtime.iexec D P s (.other (.readStream nProc))).1
        s := (save D P s nProc).1
        cp := s.log.length
    else if pick ≥ 86 && deliveries && s.log.length > 0 then
      -- ADR-0053: the notification of some earlier append arrives (again, late,
      -- or out of order); the read models are then saved as the generated
      -- Projector does
      let j := (r / 10000) % s.log.length
      out := out ++ [{ op := "deliver", proc := i, message := some j }]
      s := (Runtime.iexec D P s (.deliver i j)).1
      s := (save D P s i).1
    else
      out := out ++ [{ op := "save", proc := i }]
      s := (save D P s i).1
  return out

/-- The runtime fixtures of an entry: traces with the expected contents of
the stores after every step, and the count of each outcome. -/
def fixtures (m : CleanArch.Model) (defs : List Def) (nTraces : Nat := 24) (len : Nat := 26) (nProc : Nat := 2) :
    Except String Json := do
  let ex := defs.filter (·.export_)
  let some dec := ex.find? (·.id == m.decideId) | throw "runtime fixtures: decide not found"
  let some rep := ex.find? (·.id == m.replayId) | throw "runtime fixtures: replay not found"
  let some evo := ex.find? fun e => e.param == .prod m.state m.event && e.result == m.state
    | throw "runtime fixtures need `evolve : State → Event → State` among the IR definitions (ir_decls)"
  let some iniD := ex.find? fun i => i.param == .unit && i.result == m.state && i.paramNames == some []
    | throw "runtime fixtures need `initial : State` among the IR definitions (ir_decls)"
  let ini ← iniD.evalJson Json.null
  let D := decider dec evo ini
  -- the write model of the generated code is `replay`: it must be the fold of `evolve` from `initial`
  let models ← m.readModels.mapM fun r => do
    let some i := ex.find? (·.id == r.initialId) | throw s!"runtime fixtures: {r.initialId} not found"
    let some a := ex.find? (·.id == r.applyId) | throw s!"runtime fixtures: {r.applyId} not found"
    return (r, projection (← i.evalJson Json.null) a)
  let (args, _) ← TestGen.reachedDecideArgs dec evo (some iniD)
  let pool := (TestGen.dedupJson (args.filterMap fun a => match a with
    | .arr xs => xs[1]?
    | _ => none)).toArray
  if pool.isEmpty then throw "runtime fixtures: no command samples"
  let trivial : DataDecider.Projection Json Json := { initial := Json.null, apply := fun x _ => x }
  let mut traces : Array Json := #[]
  let mut counts : List (String × Nat) := []
  let mut staleRefused : Nat := 0
  let bump (cs : List (String × Nat)) (k : String) : List (String × Nat) :=
    if cs.any (·.1 == k) then cs.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else cs ++ [(k, 1)]
  for t in [0:nTraces] do
    let steps := chooseSteps D pool t nProc len (!models.isEmpty) ++ (if models.isEmpty then [] else rebuildTail t ++ staleTail)
    -- one run of the model per read model (the stream part is the same in each)
    let mut sys : List (Runtime.ISys String Nat Json Json) :=
      (if models.isEmpty then [trivial] else models.map (·.2)).map fun P => ⟨Runtime.init P, []⟩
    let projs := if models.isEmpty then [trivial] else models.map (·.2)
    let mut out : Array Json := #[]
    let mut cp : Nat := 0
    for st0 in steps do
      -- a command of the tail: one the process's copy of the stream accepts, if any
      let st : Step := if st0.pick then
          let state := D.replay (((sys.head?.map (·.sys.procs st0.proc)).map (·.known)).getD [])
          { st0 with command := some ((pool.find? fun c => (D.decide state c).toOption.isSome).getD pool[0]!) }
        else st0
      let pending := ((sys.head?.map (·.log.length)).getD 0) > cp
      let before := (sys.head?.map (·.sys.stream.length)).getD 0
      let mut outcome := "read"
      let mut next : List (Runtime.ISys String Nat Json Json) := []
      for (P, s) in projs.zip sys do
        let (s', o) : Runtime.ISys String Nat Json Json × Runtime.Outcome := match st.op, st.command with
          | "dispatch", _ =>
            if pending then
              let s₁ := (Runtime.iexec D P s (.other (.readSnap st.proc))).1
              let s₂ := (Runtime.iexec D P s₁ (.other (.readStream st.proc))).1
              ((save D P s₂ st.proc).1, .dispatched)
            else (s, .idle)
          | "deliver", _ =>
            let (s₁, o₁) := Runtime.iexec D P s (.deliver st.proc (st.message.getD 0))
            ((save D P s₁ st.proc).1, o₁)
          | "readStream", _ => Runtime.iexec D P s (.other (.readStream st.proc))
          | "readSnap", _ => Runtime.iexec D P s (.other (.readSnap st.proc))
          | "save", _ => save D P s st.proc
          | "crash", _ => Runtime.iexec D P s (.other (.crash st.proc))
          | "loseReadModel", _ => Runtime.iexec D P s (.other .loseReadModel)
          -- ADR-0058: damage is not an action of the procedure; a rebuild is `Runtime.rebuild`
          -- (the generation stays: damage is not a discard)
          | "damageReadModel", _ => (⟨{ s.sys with rm := damaged P s.sys st.damage }, s.log⟩, .damaged)
          | "rebuild", _ => (⟨Runtime.rebuild D P s.sys st.proc, s.log⟩, .rebuilt)
          | _, some c =>
            let (s₁, o₁) := Runtime.iexec D P s (.command st.proc st.commandId c)
            if o₁ == .accepted || o₁ == .duplicate then ((save D P s₁ st.proc).1, o₁) else (s₁, o₁)
          | _, none => (s, .read)
        outcome := o.name
        -- ADR-0059: a save that the position alone would have accepted, refused for its generation
        let l := s.sys.procs st.proc
        if !models.isEmpty && st.op == "save" && l.known.length > l.snap.2 && l.snap.2 == s.sys.rm.2 && l.seen != s.sys.gen then
          staleRefused := staleRefused + 1
        -- `Runtime.rebuild_recovers`, seen on the values
        if st.op == "rebuild" && s'.sys.rm != (P.run s'.sys.stream, s'.sys.stream.length) then
          throw "runtime fixtures: after a rebuild the read model is not the projection of the stream"
        next := next ++ [s']
      sys := next
      if st.op == "dispatch" && pending then cp := (sys.head?.map (·.log.length)).getD cp
      let some s0 := sys.head? | throw "runtime fixtures: no system"
      let appended ← (s0.sys.stream.drop before).mapM (CleanArch.plainOfWire m.event)
      let rms ← (models.zip sys).mapM fun ((r, _), s) => do
        return (r.name, Json.mkObj [("position", (s.sys.rm.2 : Nat)), ("model", ← CleanArch.plainOfWire r.ty s.sys.rm.1)])
      let expect := Json.mkObj [("version", (s0.sys.stream.length : Nat)), ("appended", Json.arr appended.toArray),
        ("readModels", Json.mkObj rms)]
      let base : List (String × Json) := [("op", st.op), ("proc", (st.proc : Nat)), ("expect", expect)]
      let extra ← match st.command with
        | some c => do
          let (uc, req) ← CleanArch.requestOfCommand m c
          counts := bump counts outcome
          pure ([("useCase", Json.str uc), ("request", req), ("outcome", Json.str outcome)] ++
            (st.commandId.map fun k => ("commandId", Json.str k)).toList)
        | none => do
          if st.op == "save" || st.op == "crash" || st.op == "loseReadModel" || st.op == "deliver" || st.op == "dispatch" ||
              st.op == "damageReadModel" || st.op == "rebuild" then
            counts := bump counts outcome
          pure (((st.message.map fun j => [("message", ((j : Nat) : Json)), ("outcome", Json.str outcome)]).getD []) ++
            (if st.op == "dispatch" || st.op == "damageReadModel" || st.op == "rebuild" then [("outcome", Json.str outcome)] else []))
      out := out.push (Json.mkObj (base ++ extra))
    -- the stored stream replays to the same state through `replay` as through the fold
    let some sEnd := sys.head? | throw "runtime fixtures: no system"
    let viaReplay ← rep.evalJson (Json.arr sEnd.sys.stream.toArray)
    unless viaReplay == D.replay sEnd.sys.stream do
      throw s!"runtime fixtures: {m.replayId} differs from the fold of evolve over the trace's events"
    traces := traces.push (Json.mkObj [("steps", Json.arr out), ("state", ← CleanArch.plainOfWire m.state viaReplay)])
  return Json.mkObj [("kind", "runtime"), ("entry", m.entry), ("idField", m.idKey), ("commandIdField", m.cmdIdKey), ("processes", (nProc : Nat)),
    ("readModels", Json.arr (m.readModels.map fun r => Json.str r.name).toArray),
    ("outcomes", Json.mkObj (counts.map fun (k, n) => (k, (n : Nat)))),
    -- ADR-0059: saves of pending events at the stored position, refused for their generation (per read model)
    ("staleSavesRefused", (staleRefused : Nat)), ("traces", Json.arr traces)]

end DomainC.RuntimeGen
