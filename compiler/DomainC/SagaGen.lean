import DomainC.Model.SagaRuntime
import DomainC.TestGen
import DomainC.Backend.SagaArch
/-!
# Traces of the model of driving a saga (ADR-0067, stage 3d)

`DomainC.Runtime.sexec` (one action of the model of stage 2, proved to be an
`SStep` or nothing) is run here on the IR evaluator: the saga is the entry's
lowered `initial`, `react`, `terminal`, `completed`, `replyTo` and `reply`,
evaluated on JSON values. The participants are one oracle aggregate that
accepts or refuses a command pseudo-randomly, depending on its own history
(any decider will do: the theorems of stage 2 hold for every one).

The actions are grouped as the generated runner performs them: `recordFact`
(read, then record the fact) and `runOnce` (read; then, for each command
whose result is not recorded, in order: send, record the result at the
version read, or read again). A send may get `retry` (nothing reaches the
participant), crash the runner after the participant recorded it, or let the
other process run a whole round before the result is recorded. Every step
records what the saga store must then hold. A harness replays the steps
against the generated TypeScript / Python, answering the sends as the trace
says, and compares.

Stage 4: a participant feed (appends recorded with a saga id) and `deliver`
are in the traces too. `emit` appends to the feed; `deliver` is
`recordFact` for each event after the checkpoint, the checkpoint moving past
each append, run normally, after losing the checkpoint, crashing at an
append, or with the other process delivering everything between reading the
feed and recording (`deliverModel`).

Stage 5: two feeds, each with its own checkpoint `saga-feed:<feed>`: the
participants' (`parts`) and the timer's (`timer`, whose appends carry the
facts without data: in the examples, the timeout that the Timer's `fired`
is translated to). A send may also race a timer delivery: the other process
delivers the timer feed after the participant recorded the command and
before the runner records its result (`Plan.race`).

Stage 6: an `emit` also carries its events as the participant appends them
(`stored`: `{"fact": input}`, the timer's `{"fired": …}`, or `{"other":
null}`), and the fixtures carry the input `fired` is translated to
(`timerInput`), so that a harness can append to the participants' generated
event stores and let `deliver` read their `sagaChangesSince`. Sequence
numbers skipped by an append are appends without a saga id.
-/
namespace DomainC.SagaGen
open Lean DomainC DomainC.IR DomainC.Backend DomainC.Runtime

abbrev Sys := SSys Unit String Nat Json (fun _ => Unit)
abbrev Act := SAction Unit String Nat Json String (fun _ => String)

/-- The participants: one aggregate whose state is the number of its events;
a command is refused when a hash of the seed, the state and the command is
0 modulo 4. -/
def oracle (seed : Nat) : Unit → DataDecider Nat String Unit Unit := fun _ =>
  { initial := 0
    decide := fun n c =>
      if (TestGen.mix64 (UInt64.ofNat (seed * 31 + n * 7 + 1) + c.hash)).toNat % 4 == 0 then .error () else .ok [()]
    evolve := fun n _ => n + 1 }

/-- The entry's saga on JSON values (commands as compressed JSON, so that
they can be compared). An evaluation failure leaves the state unchanged
here; `foldView` below fails on it. -/
structure Defs where
  ini : Json
  rea : Def
  ter : Def
  com : Def
  rto : Def
  rep : Def

def sagaOf (d : Defs) : Saga Json Json String where
  initial := d.ini
  react s x := match d.rea.evalJson (Json.arr #[s, x]) with
    | .ok (.arr #[s', .arr cs]) => (s', (cs.map (·.compress)).toList)
    | _ => (s, [])
  terminal s := (d.ter.evalJson s).toOption == some (Json.bool true)
  completed s := (d.com.evalJson s).toOption == some (Json.bool true)
  replyTo x := match d.rto.evalJson x with
    | .ok j => match j.getObjValAs? String "_tag", j.getObjVal? "value" with
      | .ok "Some", .ok (.arr #[c, .bool ok]) => some (c.compress, ok)
      | _, _ => none
    | .error _ => none
  compensation _ := none

def parseCmd (c : String) : Json := (Json.parse c).toOption.getD Json.null

def mkReply (d : Defs) (c : String) (ok : Bool) : Json :=
  (d.rep.evalJson (Json.arr #[parseCmd c, Json.bool ok])).toOption.getD Json.null

def route (c : String) : (_ : Unit) × String := ⟨(), c⟩

def inId : InId String → String
  | .fact f => "fact:" ++ f
  | .reply (j, n) => s!"reply:{j}/{n}"

def cmdId (sagaId : String) : CmdId → String
  | (j, n) => s!"{sagaId}/{j}/{n}"

/-- How a send of a round goes. -/
inductive Plan where
  /-- the participant records its answer; the runner records the result -/
  | answer
  /-- nothing reaches the participant: the round stops -/
  | retry
  /-- the participant records its answer; the runner crashes -/
  | crash
  /-- the participant records its answer; the other process `q` runs a round
  that records this result and gets `retry` for its next send; then the
  runner records the result (refused: it reads again and carries on) -/
  | interrupt (q : Nat)
  /-- the participant records its answer; the other process `q` delivers the
  timer feed; then the runner records the result (stage 5) -/
  | race (q : Nat)

structure Send where
  cid : CmdId
  cmd : String
  answer : String
  crash : Bool := false
  interrupt : Option Nat := none
  race : Option Nat := none
  /-- How recording the result went (`done`, `duplicate`, `conflict`), when it was tried. -/
  reply : Option SOutcome := none
  deriving Inhabited

structure Ctx where
  seed : Nat
  d : Defs

def ex (x : Ctx) (s : Sys) (a : Act) : Sys × SOutcome :=
  sexec (oracle x.seed) (sagaOf x.d) route (mkReply x.d) s a

/-- What `runOnce` of the generated runner does, as actions of the model.
`plan k` says how the `k`-th send of this round goes. `deliverT a q s` is
the timer delivery of the other process `q` that a `race` runs (`a`: what it
keeps between deliveries). Returns the system, `a`, the sends (with those of
an interrupting round, in order), and the result: (sent, recorded, retry)
or a crash. -/
def runOnce {α : Type} (x : Ctx) (deliverT : α → Nat → Sys → α × Sys) :
    Nat → Sys → α → Nat → (Nat → Plan) → Sys × α × Array Send × Except String (Nat × Nat × Bool)
  | 0, s, a, _, _ => (s, a, #[], .error "out of fuel")
  | fuel + 1, s0, a0, p, plan => Id.run do
    let mut s := (ex x s0 (.read p)).1
    let mut a := a0
    let mut sends : Array Send := #[]
    let mut sent := 0
    let mut recorded := 0
    for _ in [0:fuel] do
      match pendingIds (sagaOf x.d) (s.procs p) with
      | [] => return (s, a, sends, .ok (sent, recorded, false))
      | (cid, c) :: _ =>
        sent := sent + 1
        match plan (sent - 1) with
        | .retry =>
          sends := sends.push { cid, cmd := c, answer := "retry" }
          return (s, a, sends, .ok (sent, recorded, true))
        | .crash =>
          let (s₁, o) := ex x s (.send p cid c)
          sends := sends.push { cid, cmd := c, answer := o.name, crash := true }
          return ((ex x s₁ (.crash p)).1, a, sends, .error "crashed after the participant recorded the command")
        | pl =>
          let (s₁, o) := ex x s (.send p cid c)
          let q := match pl with | .interrupt q => some q | _ => none
          let rq := match pl with | .race q => some q | _ => none
          let mine := sends.size
          sends := sends.push { cid, cmd := c, answer := o.name, interrupt := q, race := rq }
          s := s₁
          if let some q := q then
            -- the other round records this command's result (its first send) and
            -- gets `retry` after that: the runner must read again and carry on
            let (s₂, a₂, more, _) := runOnce x deliverT fuel s a q (fun j => if j == 0 then .answer else .retry)
            s := s₂
            a := a₂
            sends := sends ++ more
          if let some q := rq then
            -- the timer fires meanwhile: the other process delivers it first
            let (a₂, s₂) := deliverT a q s
            a := a₂
            s := s₂
          let (s₃, o₃) := ex x s (.recordReply p cid c (o == .accepted))
          sends := sends.set! mine { sends[mine]! with reply := some o₃ }
          if o₃ == .done then
            recorded := recorded + 1
            s := s₃
          else
            s := (ex x s₃ (.read p)).1
    return (s, a, sends, .error "out of fuel")

/-- The saga store as the generated `view` computes it, failing if the
saga's definitions fail to evaluate. -/
def foldView (d : Defs) (L : List (InId String × Json)) : Except String (Json × Bool × Bool) := do
  let mut st := d.ini
  for (_, x) in L do
    match ← d.rea.evalJson (Json.arr #[st, x]) with
    | .arr #[s', .arr _] => st := s'
    | j => throw s!"saga fixtures: react returned {j.compress}"
  let t ← d.ter.evalJson st
  let c ← d.com.evalJson st
  return (st, t == Json.bool true, c == Json.bool true)

def expectOf (m : SagaArch.Model) (d : Defs) (s : Sys) : Except String Json := do
  let (st, t, c) ← foldView d s.log
  let log ← s.log.mapM fun (i, x) => do
    return Json.mkObj [("id", Json.str (inId i)), ("input", ← CleanArch.plainOfWire m.input x)]
  let pend := (pendingIds (sagaOf d) s.log).map fun ((j, n), _) => Json.str s!"{j}/{n}"
  return Json.mkObj [("version", (s.log.length : Nat)), ("log", Json.arr log.toArray),
    ("state", ← CleanArch.plainOfWire m.state st), ("terminal", Json.bool t), ("completed", Json.bool c),
    ("pending", Json.arr pend.toArray)]

/-- An append of a participant recorded with a saga id (what `deliver` reads
from a `ParticipantFeed`): its events are inputs of the saga, or `none` for
an event that `translate` turns into nothing. -/
structure Change where
  seq : Nat
  sagaId : String
  agg : String
  version : Nat
  events : Array (Option Json)
  deriving Inhabited

/-- The feeds of the traces: the participants', and the timer's (stage 5). -/
def feedName : String := "parts"
def timerFeed : String := "timer"

/-- A feed of the traces: its appends, the last sequence, the checkpoint of
`saga-feed:<name>` (one store for both processes), the versions of its
aggregates. -/
structure FeedSt where
  name : String
  changes : Array Change := #[]
  seq : Nat := 0
  cp : Nat := 0
  versions : List (String × Nat) := []
  deriving Inhabited

/-- What `deliver` of the generated runner does with the appends `changes`
read after the checkpoint `from`, as actions of the model: for each event
that is an input, `recordFact` (read, then record) under the id
`<feed>/<aggregate id>/<version of the event>`; the checkpoint moves past each
append. Inputs of other saga instances are kept as a set of ids (`others`).
`crashAt`: the runner stops at that append (its events are not recorded,
the checkpoint stays before it). Returns the system, `others`, the
checkpoint and (changes, recorded, checkpoint, sagas) or the crash. -/
def deliverModel (x : Ctx) (feed : String) (sagaId : String) (p : Nat) (s0 : Sys) (others0 : List String) (fromCp : Nat)
    (changes : Array Change) (crashAt : Option Nat) (counts0 : List (String × Nat)) :
    Sys × List String × Nat × List (String × Nat) × Except String (Nat × Nat × Nat × List String) := Id.run do
  let bump (cs : List (String × Nat)) (k : String) : List (String × Nat) :=
    if cs.any (·.1 == k) then cs.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else cs ++ [(k, 1)]
  let mut s := s0
  let mut others := others0
  let mut cp := fromCp
  let mut recorded := 0
  let mut sagas : List String := []
  let mut counts := counts0
  for ch in changes do
    if crashAt == some ch.seq then
      return (s, others, cp, counts, .error "crashed while delivering")
    for i in [0:ch.events.size] do
      match ch.events[i]! with
      | none => pure ()
      | some inp =>
        let fid := s!"{feed}/{ch.agg}/{ch.version + i + 1}"
        let mut fresh := false
        if ch.sagaId == sagaId then
          let s₁ := (ex x s (.read p)).1
          let done := match foldView x.d s₁.log with
            | .ok (_, t, c) => t && c
            | .error _ => false
          let (s₂, o) := ex x s₁ (.recordFact p fid inp)
          s := s₂
          fresh := o == .done
          if fresh && done then
            counts := bump counts "deliver.after_completed"
            if feed == timerFeed then counts := bump counts "timer.after_completed"
        else
          let key := ch.sagaId ++ " " ++ fid
          fresh := !others.contains key
          if fresh then others := others ++ [key]
          counts := bump counts "deliver.other_saga"
        if fresh then
          recorded := recorded + 1
          unless sagas.contains ch.sagaId do sagas := sagas ++ [ch.sagaId]
          counts := bump counts "deliver.recorded"
          if feed == timerFeed then counts := bump counts "timer.recorded"
        else counts := bump counts "deliver.duplicate"
    cp := ch.seq
  return (s, others, cp, counts, .ok (changes.size, recorded, cp, sagas))

def rnd (seed k j : Nat) : Nat := (TestGen.mix64 (UInt64.ofNat (seed * 7919 + k * 104729 + j * 15485863 + 1))).toNat

/-- The saga fixtures of an entry: `nTraces` traces of `len` steps of two
processes, with the expected saga store after every step, and the count of
each kind of event (so that a test can see the traces reach them). -/
def fixtures (m : SagaArch.Model) (defs : List Def) (nTraces : Nat := 48) (len : Nat := 24) (nProc : Nat := 2) :
    Except String Json := do
  let ex' := defs.filter (·.export_)
  let find (id : String) : Except String Def := match ex'.find? (·.id == id) with
    | some d => pure d
    | none => throw s!"saga fixtures: {id} not found"
  let iniD ← find m.initialId
  let d : Defs := { ini := ← iniD.evalJson Json.null, rea := ← find m.reactId, ter := ← find m.terminalId,
                    com := ← find m.completedId, rto := ← find m.replyToId, rep := ← find m.replyId }
  -- facts: samples of the input type that are not results
  let facts := (TestGen.dedupJson ((TestGen.samples 48 m.input).filter fun x =>
    ((sagaOf d).replyTo x).isNone && (d.rea.evalJson (Json.arr #[d.ini, x])).toOption.isSome)).toArray
  if facts.isEmpty then throw "saga fixtures: no sample input that is not a result"
  -- the timer's facts: those that carry the least data (the timeout)
  let size (j : Json) : Nat := j.compress.length
  let least := facts.foldl (fun n j => min n (size j)) (size facts[0]!)
  -- one of them: the input the timer's `fired` is translated to (stage 6)
  let timerFacts := (facts.filter (size · == least)).extract 0 1
  let timerInput ← CleanArch.plainOfWire m.input timerFacts[0]!
  let mut counts : List (String × Nat) := []
  let bump (cs : List (String × Nat)) (k : String) : List (String × Nat) :=
    if cs.any (·.1 == k) then cs.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else cs ++ [(k, 1)]
  let mut traces : Array Json := #[]
  for t in [0:nTraces] do
    let x : Ctx := { seed := t, d }
    let sagaId := s!"saga-{t}"
    let mut s : Sys := SSys.init
    let mut steps : Array Json := #[]
    let mut factIds : Array (String × Json) := #[]
    -- the feeds read by `deliver` (the participants', the timer's), and the
    -- inputs recorded for other saga instances
    let mut feeds : Array FeedSt := #[{ name := feedName }, { name := timerFeed }]
    let mut others : List String := []
    -- the timer delivery of the other process during a send (`Plan.race`)
    let deliverT : Array FeedSt × List String × List (String × Nat) → Nat → Sys →
        (Array FeedSt × List String × List (String × Nat)) × Sys := fun (fs, os, cs) q s₀ =>
      let f := fs[1]!
      let snapshot := f.changes.filter (·.seq > f.cp)
      let (s₁, os₁, cp₁, cs₁, res) := deliverModel x timerFeed sagaId q s₀ os f.cp snapshot none (bump cs "send.race")
      let cs₂ := match res with
        | .ok (_, rc, _, _) => if rc > 0 then bump cs₁ "send.race.recorded" else cs₁
        | .error _ => cs₁
      ((fs.set! 1 { f with cp := cp₁ }, os₁, cs₂), s₁)
    for k in [0:len] do
      let r := rnd t k 0
      let p := (r / 100) % nProc
      let pick := r % 100
      -- the feed of an `emit` or a `deliver`: the timer's one time in three
      let fi := if rnd t k 7 % 3 == 0 then 1 else 0
      let mut step : List (String × Json) := [("proc", (p : Nat))]
      if pick < 10 then
        -- a participant (or the timer) appends with a saga id (mostly this
        -- instance's): one or two events, each an input of the saga or nothing
        let f := feeds[fi]!
        let agg := if fi == 1 then "t0" else s!"a{(r / 1000) % 2}"
        let target := if (r / 10000) % 10 == 0 then sagaId ++ "-other" else sagaId
        let n := 1 + (r / 100000) % 2
        let pool := if fi == 1 then timerFacts else facts
        let mut evs : Array (Option Json) := #[]
        for i in [0:n] do
          let ri := rnd t k (i + 50)
          evs := evs.push (if ri % 7 == 0 then none else some pool[(ri / 10) % pool.size]!)
        let v := (f.versions.lookup agg).getD 0
        let seq := f.seq + 1 + (r / 1000000) % 2
        feeds := feeds.set! fi { f with changes := f.changes.push { seq, sagaId := target, agg, version := v, events := evs },
                                        seq, versions := (agg, v + n) :: f.versions.filter (·.1 != agg) }
        counts := bump counts "emit"
        if fi == 1 then counts := bump counts "timer.emit"
        let evJs ← evs.toList.mapM fun e => match e with
          | none => pure Json.null
          | some inp => CleanArch.plainOfWire m.input inp
        -- stage 6: the events as the participant appends them (the harness's
        -- event type): the timer's `fired`, a participant's event carrying a
        -- fact, or an event that `translate` turns into nothing
        let stored := evJs.map fun e =>
          if e.isNull then Json.mkObj [("other", Json.null)]
          else if fi == 1 then Json.mkObj [("fired", Json.mkObj [("deadline", Json.str agg)])]
          else Json.mkObj [("fact", e)]
        step := step ++ [("op", Json.str "emit"), ("feed", Json.str f.name), ("sagaId", Json.str target),
          ("aggregateId", Json.str agg), ("sequence", (seq : Nat)), ("version", (v : Nat)), ("events", Json.arr evJs.toArray),
          ("stored", Json.arr stored.toArray)]
      else if pick < 20 then
        -- `deliver`: normally; after losing the checkpoint; crashing at an
        -- append; or with the other process delivering everything between
        -- reading the feed and recording
        let f := feeds[fi]!
        let q := (r / 1000) % 100
        let lose := q < 15
        let mut cp := f.cp
        if lose then
          cp := 0
          counts := bump counts "deliver.lost"
          if fi == 1 then counts := bump counts "timer.lost"
        let snapshot := f.changes.filter (·.seq > cp)
        let crashAt : Option Nat := if 15 ≤ q && q < 30 && snapshot.size > 0 then
          some snapshot[(r / 100000) % snapshot.size]!.seq else none
        let interrupt : Option Nat := if 30 ≤ q && q < 45 then some ((p + 1) % nProc) else none
        if crashAt.isSome then counts := bump counts "deliver.crash"
        let mut c₀ := counts
        let cp0 := cp
        if let some q' := interrupt then
          c₀ := bump c₀ "deliver.interrupt"
          let (s₁, o₁, cp₁, c₁, _) := deliverModel x f.name sagaId q' s others cp snapshot none c₀
          s := s₁; others := o₁; c₀ := c₁
          cp := cp₁
        -- the runner read its checkpoint and the feed before the other process ran
        let (s₂, o₂, cp₂, c₂, res) := deliverModel x f.name sagaId p s others cp0 snapshot crashAt c₀
        s := s₂; others := o₂; counts := c₂
        feeds := feeds.set! fi { f with cp := cp₂ }
        let result : Json := match res with
          | .ok (n, rc, c, sg) => Json.mkObj [("changes", (n : Nat)), ("recorded", (rc : Nat)), ("checkpoint", (c : Nat)),
              ("sagas", Json.arr (sg.map Json.str).toArray)]
          | .error e => Json.mkObj [("error", Json.str e)]
        step := step ++ [("op", Json.str "deliver"), ("feed", Json.str f.name), ("lose", Json.bool lose)] ++
          (crashAt.map fun c => [("crashAt", ((c : Nat) : Json))]).toList.flatten ++
          (interrupt.map fun q' => [("interrupt", ((q' : Nat) : Json))]).toList.flatten ++ [("result", result)]
      else if pick < 34 then
        -- a fact: mostly new; sometimes an id recorded before (with any input)
        let x0 := facts[(r / 1000) % facts.size]!
        let again := (r / 100000) % 5 == 0 && factIds.size > 0
        let f := if again then (factIds[(r / 1000000) % factIds.size]!).1 else s!"f{k}"
        unless again do factIds := factIds.push (f, x0)
        let s₁ := (ex x s (.read p)).1
        let (s₂, o) := ex x s₁ (.recordFact p f x0)
        let result := if o == .done then "recorded" else if o == .duplicate then "duplicate" else o.name
        counts := bump counts ("fact." ++ result)
        s := s₂
        step := step ++ [("op", Json.str "fact"), ("id", Json.str f), ("input", ← CleanArch.plainOfWire m.input x0),
          ("result", Json.str result)]
      else if pick < 88 then
        let plan : Nat → Plan := fun j =>
          let q := (rnd t k (j + 1)) % 100
          if q < 10 then .retry else if q < 20 then .crash else if q < 30 then .interrupt ((p + 1) % nProc)
          else if q < 40 then .race ((p + 1) % nProc) else .answer
        let (s₁, (fs₁, os₁, cs₁), sends, res) := runOnce x deliverT 32 s (feeds, others, counts) p plan
        s := s₁; feeds := fs₁; others := os₁; counts := cs₁
        for sd in sends do
          counts := bump counts ("send." ++ sd.answer)
          if sd.crash then counts := bump counts "send.crash"
          if sd.interrupt.isSome then counts := bump counts "send.interrupt"
          if let some o := sd.reply then counts := bump counts ("reply." ++ o.name)
        let js ← sends.toList.mapM fun sd => do
          return Json.mkObj ([("commandId", Json.str (cmdId sagaId sd.cid)), ("command", ← CleanArch.plainOfWire m.command (parseCmd sd.cmd)),
            ("answer", Json.str sd.answer)] ++ (if sd.crash then [("crash", Json.bool true)] else []) ++
            (sd.interrupt.map fun q => [("interrupt", ((q : Nat) : Json))]).toList.flatten ++
            (sd.race.map fun q => [("race", ((q : Nat) : Json))]).toList.flatten)
        let result : Json := match res with
          | .ok (n, rc, rt) => Json.mkObj [("sent", (n : Nat)), ("recorded", (rc : Nat)), ("retry", Json.bool rt)]
          | .error e => Json.mkObj [("error", Json.str e)]
        if let .error "out of fuel" := res then throw "saga fixtures: a round did not end"
        step := step ++ [("op", Json.str "run"), ("sends", Json.arr js.toArray), ("result", result)]
      else
        -- another process appends to the participant (the harness has nothing to do)
        let (s₁, o) := ex x s (.other () s!"other-{k}")
        counts := bump counts ("other." ++ o.name)
        s := s₁
        step := step ++ [("op", Json.str "other")]
      steps := steps.push (Json.mkObj (step ++ [("expect", ← expectOf m d s)]))
    traces := traces.push (Json.mkObj [("sagaId", Json.str sagaId), ("steps", Json.arr steps)])
  return Json.mkObj [("kind", "saga"), ("entry", m.entry), ("processes", (nProc : Nat)), ("timerInput", timerInput),
    ("outcomes", Json.mkObj (counts.map fun (k, n) => (k, (n : Nat)))), ("traces", Json.arr traces)]

end DomainC.SagaGen
