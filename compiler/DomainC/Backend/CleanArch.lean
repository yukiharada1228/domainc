import DomainC.Backend.TSApi
import DomainC.Backend.PythonIR
import DomainC.Sha256
/-!
# Clean-architecture layout around a decider (ADR-0047)

`generate --arch clean` places the generated pure logic in `domain/` and
derives the layers around it mechanically from the decider's signature
(`decide : State → Command → Except Error (List Event)`, `replay`):

* `application/` — one use case per command (input data, input port, output
  data, output port, interactor), the event store port, and the one shared
  application rule: load, replay, decide, append;
* `adapters/` — controller (plain JSON request → input data), presenter
  (output data → view model), an in-memory event store;
* `main` — the composition root.

Dependencies point inwards only. Frameworks, databases and transports are
out of scope: they plug in behind the event store port and in front of the
controller. Everything here is glue without business rules, printed from
the types; like the façade it is NOT verified (ADR-0030).
-/
namespace DomainC.Backend.CleanArch
open Lean DomainC.IR

/-- How the command type is split into use cases. -/
inductive Shape where
  /-- An inductive with data: one use case per constructor. -/
  | variant
  /-- A record with an enum field `kind`: one use case per kind; the other
  fields are the input. -/
  | kinded (kindTy : Ty)
  /-- An enum: one use case per value, without input fields. -/
  | enum
  /-- Anything else: a single use case `execute` taking the command. -/
  | opaque
  deriving Inhabited

structure UseCase where
  /-- Lean name of the constructor / kind (`startTrial`), or `execute`. -/
  name : String
  fields : List (String × Ty)
  deriving Inhabited

/-- A query (ADR-0048): a function whose first parameter is the read model;
its other parameters are the input. -/
structure Query where
  /-- Last component of the Lean name (`billingNet`). -/
  name : String
  defId : String
  fields : List (String × Ty)
  result : Ty
  deriving Inhabited

/-- A read model (ADR-0048): a fold of `apply` over the events from `initial`. -/
structure ReadModel where
  name : String
  initialId : String
  applyId : String
  ty : Ty
  queries : List Query
  deriving Inhabited

structure Model where
  entry : String
  stem : String
  decideId : String
  replayId : String
  state : Ty
  command : Ty
  event : Ty
  error : Ty
  shape : Shape
  useCases : List UseCase
  /-- JSON key (and TS field) of the aggregate id in requests. -/
  idKey : String
  /-- JSON key (and TS field) of the optional command id in requests (ADR-0052). -/
  cmdIdKey : String := "commandId"
  /-- JSON key (and TS field) of the optional flag asking to record a refusal
  of the command (ADR-0067: commands a saga sends). -/
  refusalKey : String := "recordRefusal"
  /-- ADR-0067 stage 3c: the optional request field holding the saga id recorded with the append. -/
  sagaKey : String := "sagaId"
  /-- Query side (empty: the layout has the command side only). -/
  readModels : List ReadModel := []
  /-- ADR-0062: the event schema versions (`event_schemas`), up to the
  decider's (the last one is the decider's event type); empty: none declared. -/
  schemas : List Ty := []
  /-- The upcast from each version to the next (`schemas.length - 1` of them). -/
  upcastIds : List String := []
  /-- The Lean names of the versions in `schemas`, and their fingerprints: the
  SHA-256 of the JSON of each IR type, as in `domainc-manifest.json`. -/
  schemaNames : List String := []
  schemaFingerprints : List String := []
  /-- ADR-0065: the declared event schema of the events stored without one
  (`legacy_event_schema`); `none`: not declared. -/
  legacySchema : Option Nat := none
  deriving Inhabited

def Model.queries (m : Model) : List (ReadModel × Query) :=
  m.readModels.flatMap fun r => r.queries.map fun x => (r, x)

def capFirst := PythonIR.capFirst
def snake := PythonIR.snake
def q (s : String) : String := "\"" ++ s ++ "\""
def lines (xs : List String) : String := "\n".intercalate xs ++ "\n"

/-- `order_es` ↦ `OrderEs`. -/
def pascalStem (stem : String) : String := String.join ((stem.splitOn "_").map capFirst)

def need (what : String) : String :=
  s!"--arch clean needs a decider among the entry's IR definitions: `decide : State → Command → Except Error (List Event)` " ++
  s!"and `replay : List Event → State` ({what}). See docs/guide.md."

def analyze (entry stem : String) (defs : List Def) (projections : List (String × String × String) := [])
    (queries : List (String × String) := []) (eventSchemas : List Ty := []) (upcastFns : List String := [])
    (schemaNames : List String := []) (legacyEventSchema : Option Nat := none) : Except String Model := do
  let exported := defs.filter (·.export_)
  let one (n : String) : Except String Def :=
    match exported.filter (fun d => TSApi.lastComp d.id == n) with
    | [d] => pure d
    | [] => throw (need s!"no exported definition named `{n}`")
    | _ => throw (need s!"several exported definitions are named `{n}`")
  let dec ← one "decide"
  let rep ← one "replay"
  let (state, command) ← match dec.param.components 2, dec.paramNames.map (·.length) with
    | some [s, c], some 2 => pure (s, c)
    | _, _ => throw (need "`decide` must take the state and the command")
  let (error, event) ← match dec.result with
    | .result e (.list ev) => pure (e, ev)
    | _ => throw (need "`decide` must return `Except Error (List Event)`")
  unless rep.param == .list event && rep.result == state && rep.paramNames.map (·.length) == some 1 do
    throw (need "`replay` must take the list of events and return the state")
  let (shape, useCases) : Shape × List UseCase := match command with
    | .enum _ cs => (.enum, cs.map fun c => { name := c, fields := [] })
    | t@(.named _ fs inner) =>
      if t.isVariant then (.variant, (TSApi.variantCtors t).map fun (c, flds) => { name := c, fields := flds })
      else match inner.components fs.length with
        | some ts =>
          let fts := fs.zip ts
          match fts.find? (·.1 == "kind") with
          | some (_, kt@(.enum _ cs)) => (.kinded kt, cs.map fun c => { name := c, fields := fts.filter (·.1 != "kind") })
          | _ => (.opaque, [{ name := "execute", fields := [("command", command)] }])
        | none => (.opaque, [{ name := "execute", fields := [("command", command)] }])
    | _ => (.opaque, [{ name := "execute", fields := [("command", command)] }])
  if useCases.isEmpty then throw "--arch clean: the command type has no constructors, so there is no use case"
  for u in useCases do
    unless TSApi.isIdent u.name && u.fields.all (TSApi.isIdent ·.1) do
      throw s!"--arch clean: use case '{u.name}' has a name that is not an ASCII identifier"
  let distinct (xs : List String) := xs.eraseDups.length == xs.length
  -- ADR-0048: read models (initial, apply) and the queries on them
  let find (id what : String) : Except String Def :=
    match exported.find? (·.id == id) with
    | some d => pure d
    | none => throw s!"--arch clean: the {what} {id} is not an exported IR definition of the entry"
  let mut readModels : List ReadModel := []
  for (name, initId, applyId) in projections do
    unless TSApi.isIdent name && name.front.isLower do
      throw s!"--arch clean: read model name '{name}' must be an identifier starting with a lower-case letter"
    let ini ← find initId "initial value of a read model"
    let app ← find applyId "step of a read model"
    unless ini.param == .unit && ini.paramNames == some [] do
      throw s!"--arch clean: {initId} must be a constant (the initial value of the read model '{name}')"
    let r := ini.result
    unless app.param.components 2 == some [r, event] && app.result == r && app.paramNames.map (·.length) == some 2 do
      throw s!"--arch clean: {applyId} must have the type ReadModel → Event → ReadModel, with the type of {initId} and the decider's event type"
    let mut qs : List Query := []
    for (rm, qid) in queries do
      if rm != name then continue
      let qd ← find qid "query"
      let bad := s!"--arch clean: the query {qid} must take the read model '{name}' as its first parameter"
      let some names := qd.paramNames | throw bad
      match names, qd.param.components names.length with
      | _ :: restN, some (t :: restT) =>
        unless t == r do throw bad
        qs := qs ++ [{ name := TSApi.lastComp qid, defId := qid, fields := restN.zip restT, result := qd.result }]
      | _, _ => throw bad
    readModels := readModels ++ [{ name, initialId := initId, applyId, ty := r, queries := qs }]
  for (rm, qid) in queries do
    unless projections.any (·.1 == rm) do
      throw s!"--arch clean: the query {qid} names the read model '{rm}', which is not registered"
  unless distinct (readModels.map (capFirst ·.name)) && distinct (readModels.map (snake ·.name)) do
    throw "--arch clean: two read models would get the same name"
  let allQueries := readModels.flatMap (·.queries)
  for x in allQueries do
    unless TSApi.isIdent x.name && x.fields.all (TSApi.isIdent ·.1) do
      throw s!"--arch clean: query '{x.name}' has a name that is not an ASCII identifier"
  let ucNames := useCases.map (·.name) ++ allQueries.map (·.name)
  unless distinct (ucNames.map capFirst) && distinct (ucNames.map snake) do
    throw "--arch clean: two commands or queries would get the same use case name (names must differ beyond letter case and underscores)"
  let fieldNames := useCases.flatMap (·.fields.map (·.1)) ++ allQueries.flatMap (·.fields.map (·.1))
  let some idKey := ["aggregateId", "streamId", "aggregateKey", "domaincAggregateId"].find? fun k =>
      !fieldNames.contains k && !(fieldNames.map snake).contains (snake k)
    | throw "--arch clean: no free name for the aggregate id field"
  let some cmdIdKey := ["commandId", "requestId", "idempotencyKey", "domaincCommandId"].find? fun k =>
      k != idKey && !fieldNames.contains k && !(fieldNames.map snake).contains (snake k)
    | throw "--arch clean: no free name for the command id field"
  let some refusalKey := ["recordRefusal", "domaincRecordRefusal"].find? fun k =>
      k != idKey && k != cmdIdKey && !fieldNames.contains k && !(fieldNames.map snake).contains (snake k)
    | throw "--arch clean: no free name for the refusal flag field"
  let some sagaKey := ["sagaId", "domaincSagaId"].find? fun k =>
      k != idKey && k != cmdIdKey && k != refusalKey && !fieldNames.contains k && !(fieldNames.map snake).contains (snake k)
    | throw "--arch clean: no free name for the saga id field"
  -- ADR-0062: the versions up to the decider's, and the upcasts between them
  let mut schemas : List Ty := []
  let mut upcastIds : List String := []
  unless eventSchemas.isEmpty do
    let some k := (List.range eventSchemas.length).find? (eventSchemas[·]! == event)
      | throw "--arch clean: the decider's event type is not one of the event schemas (event_schemas)"
    schemas := eventSchemas.take (k + 1)
    for i in List.range k do
      let id := upcastFns[i]!
      let some d := exported.find? (·.id == id)
        | throw s!"--arch clean: the upcast {id} (from version {i + 1} to {i + 2} of the event schemas) must be among the IR definitions (ir_decls), to read events stored in version {i + 1}"
      unless d.param == eventSchemas[i]! && d.result == eventSchemas[i + 1]! && d.paramNames.map (·.length) == some 1 do
        throw s!"--arch clean: the upcast {id} must take an event of version {i + 1} of the event schemas and return one of version {i + 2}"
      upcastIds := upcastIds ++ [id]
  -- ADR-0065: the declared schema of the events stored without one
  if let some n := legacyEventSchema then
    if schemas.isEmpty then
      throw "--arch clean: legacy_event_schema needs event_schemas (it names one of them)"
    unless 1 ≤ n && n ≤ schemas.length do
      throw s!"--arch clean: legacy_event_schema = {n} is not one of the event schemas up to the decider's (1 to {schemas.length})"
  return { legacySchema := legacyEventSchema, entry, stem, decideId := dec.id, replayId := rep.id, state, command, event, error, shape, useCases, idKey, cmdIdKey, refusalKey, sagaKey, readModels,
           schemas, upcastIds, schemaNames := schemaNames.take schemas.length,
           schemaFingerprints := schemas.map fun t => Sha256.hex t.toJson.compress }

/-- Whether the plain JSON of a type can be `null` (an option around it then
needs the `{"some": …}` form). -/
partial def nullable : Ty → Bool
  | .unit | .option _ => true
  | t@(.named _ fs inner) => !t.isVariant && (inner.components fs.length).isNone && nullable inner
  | _ => false

structure File where
  path : String
  content : String

/-- The plain JSON (requests and view models, `plain_json`) of a value given
in the value format of the fixtures. Used to state expected results in the
form the generated controller and presenter use (ADR-0050). -/
partial def plainOfWire : Ty → Json → Except String Json
  | .nat, j => Json.str <$> j.getObjValAs? String "$nat"
  | .int, j => Json.str <$> j.getObjValAs? String "$int"
  | .bool, j | .enum _ _, j => pure j
  | .unit, _ => pure Json.null
  | .prod a b, j => do
    let xs ← j.getArr?
    match xs.toList with
    | [x, y] => return Json.arr #[← plainOfWire a x, ← plainOfWire b y]
    | _ => throw "plain JSON: expected a pair"
  | .sum a b, j => do
    let v ← j.getObjVal? "value"
    match ← j.getObjValAs? String "_tag" with
    | "Inl" => return Json.mkObj [("inl", ← plainOfWire a v)]
    | _ => return Json.mkObj [("inr", ← plainOfWire b v)]
  | .option a, j => do
    match ← j.getObjValAs? String "_tag" with
    | "None" => return Json.null
    | _ =>
      let v ← plainOfWire a (← j.getObjVal? "value")
      return if nullable a then Json.mkObj [("some", v)] else v
  | .result e a, j => do
    match ← j.getObjValAs? String "_tag" with
    | "Ok" => return Json.mkObj [("ok", ← plainOfWire a (← j.getObjVal? "value"))]
    | _ => return Json.mkObj [("error", ← plainOfWire e (← j.getObjVal? "error"))]
  | .list a, j => do return Json.arr (← (← j.getArr?).mapM (plainOfWire a))
  | t@(.named _ fs inner), j =>
    if t.isVariant then do
      -- walk the nested sum to the constructor
      let ctors := TSApi.variantCtors t
      let rec walk (i : Nat) (fuel : Nat) (v : Json) : Except String (Nat × Json) :=
        match fuel with
        | 0 => pure (i, v)
        | fuel + 1 =>
          if i + 1 ≥ ctors.length then pure (i, v) else do
            let w ← v.getObjVal? "value"
            match ← v.getObjValAs? String "_tag" with
            | "Inl" => pure (i, w)
            | _ => walk (i + 1) fuel w
      let (i, payload) ← walk 0 ctors.length j
      let some (c, flds) := ctors[i]? | throw "plain JSON: bad variant"
      let fields ← flds.mapM fun (f, ft) => do return (f, ← plainOfWire ft (← payload.getObjVal? f))
      return Json.mkObj ((TSApi.tagField t, Json.str c) :: fields)
    else match inner.components fs.length with
      | some ts => do
        let fields ← (fs.zip ts).mapM fun (f, ft) => do return (f, ← plainOfWire ft (← j.getObjVal? f))
        return Json.mkObj fields
      | none => plainOfWire inner j

/-- A command value (value format of the fixtures) as the use case it
belongs to and the request of that use case, without the aggregate id. -/
def requestOfCommand (m : Model) (c : Json) : Except String (String × Json) := do
  let plain ← plainOfWire m.command c
  let without (key : String) : Json := match plain with
    | .obj kvs => Json.mkObj ((kvs.fold (fun acc k v => (k, v) :: acc) []).filter (·.1 != key))
    | j => j
  match m.shape with
  | .variant =>
    let tag := TSApi.tagField m.command
    return (← plain.getObjValAs? String tag, without tag)
  | .kinded _ => return (← plain.getObjValAs? String "kind", without "kind")
  | .enum => return (← plain.getStr?, Json.mkObj [])
  | .opaque => return ("execute", Json.mkObj [("command", plain)])

/-! ## TypeScript -/
namespace TS

def header (m : Model) (what : String) : String :=
  s!"// Generated by domainc (clean architecture, ADR-0047) for {m.entry}. Do not edit.\n// {what}\n" ++
  "// Glue without business rules; not verified (the proofs cover the model).\n"

/-- A type of the domain module, as seen from another module. -/
def ty (info : TSApi.Info) (t : Ty) : String :=
  (TSApi.apiTy "domain.Nat" (info.aliases.map fun (t, a) => (t, "domain." ++ a)) none t).replace "Result<" "domain.Result<"

def strs (xs : List String) : String := "[" ++ ", ".intercalate (xs.map q) ++ "]"

partial def desc : Ty → String
  | .nat => "{ k: \"nat\" }"
  | .int => "{ k: \"int\" }"
  | .bool => "{ k: \"bool\" }"
  | .unit => "{ k: \"unit\" }"
  | .enum _ cs => "{ k: \"enum\", cs: " ++ strs cs ++ " }"
  | .prod a b => "{ k: \"prod\", a: " ++ desc a ++ ", b: " ++ desc b ++ " }"
  | .sum a b => "{ k: \"sum\", a: " ++ desc a ++ ", b: " ++ desc b ++ " }"
  | .option a => "{ k: \"option\", a: " ++ desc a ++ ", tagged: " ++ (if nullable a then "true" else "false") ++ " }"
  | .result e a => "{ k: \"result\", e: " ++ desc e ++ ", a: " ++ desc a ++ " }"
  | .list a => "{ k: \"list\", a: " ++ desc a ++ " }"
  | t@(.named _ fs inner) =>
    if t.isVariant then
      "{ k: \"var\", tag: " ++ q (TSApi.tagField t) ++ ", cs: " ++ strs fs ++ ", alts: [" ++
        ", ".intercalate ((TSApi.variantCtors t).map fun (_, flds) => recDesc flds) ++ "] }"
    else match inner.components fs.length with
      | some ts => recDesc (fs.zip ts)
      | none => desc inner
where
  recDesc (flds : List (String × Ty)) : String :=
    "{ k: \"rec\", fs: " ++ strs (flds.map (·.1)) ++ ", cs: [" ++ ", ".intercalate (flds.map fun (_, t) => desc t) ++ "] }"

def recDesc (flds : List (String × Ty)) : String := desc.recDesc flds

/-- Names a controller method must not take. -/
def method (n : String) : String := if ["constructor", "useCases", "dispatch"].contains n then n ++ "_" else n

def eventStore (m : Model) : String :=
  header m "Gateway port: where the events of an aggregate live. Implemented in the adapters layer." ++ "
/** The events of one aggregate and the version to expect when appending.
The version of a stream is the number of its events (read models count
positions in the same unit). */
export interface EventStream<E> {
  readonly events: ReadonlyArray<E>;
  readonly version: number;
}

export type AppendResult<E = unknown> =
  | { readonly ok: true; readonly version: number }
  | { readonly ok: false; readonly actualVersion: number }
  /** The command id is already recorded for the aggregate: nothing was
  appended; `events` are what that command appended then. */
  | { readonly ok: false; readonly duplicate: true; readonly events: ReadonlyArray<E> }
  /** ADR-0067: the command id is recorded as refused: nothing was appended. */
  | { readonly ok: false; readonly refused: true };

/** One append, in the order of all appends of the store (ADR-0055). */
export interface Change {
  readonly sequence: number;
  readonly aggregateId: string;
}

/** ADR-0067: an append recorded with a saga id, and its events. `version`
is the version of the stream before the append: its events are at versions
`version + 1`, `version + 2`, ... */
export interface SagaChange<E> {
  readonly sequence: number;
  readonly aggregateId: string;
  readonly sagaId: string;
  readonly version: number;
  readonly events: ReadonlyArray<E>;
}

export interface EventStore<E> {
  load(aggregateId: string): Promise<EventStream<E>>;
  /** Appends only if the stream is still at `expectedVersion` (optimistic
  concurrency). All or nothing: the events of one append become visible
  together or not at all, also when the process stops in the middle (a
  partly written append breaks the invariants proved for the domain, and
  nothing repairs it). With a `commandId`: in the same atomic write, records that
  this command appended these events, and refuses an id already recorded for
  the aggregate (a re-sent command is applied at most once). With a `sagaId`
  (ADR-0067): records it with the append, in the same atomic write, for
  `sagaChangesSince`. */
  append(aggregateId: string, expectedVersion: number, events: ReadonlyArray<E>, commandId?: string, sagaId?: string): Promise<AppendResult<E>>;
  /** What the command with this id appended, if it was applied. Required
  for requests that carry a command id (a use case given a command id refuses
  to run on a store without it); a store used without command ids may omit
  it. */
  findCommand?(aggregateId: string, commandId: string): Promise<ReadonlyArray<E> | undefined>;
  /** ADR-0067: records that the command with this id was refused, only if the
  stream is still at `expectedVersion`, in one atomic write with that check;
  `{ ok: true, version }` when recorded (the stream is unchanged). Refuses an
  id already recorded, applied (`duplicate`) or refused (`refused`). An id
  recorded as refused is never applied: `append` with it answers
  `{ ok: false, refused: true }`. Required for requests asking to record a
  refusal (commands a saga sends); other stores may omit it. */
  refuse?(aggregateId: string, expectedVersion: number, commandId: string): Promise<AppendResult<E>>;
  /** Whether the command with this id is recorded as refused. Required with `refuse`. */
  isRefused?(aggregateId: string, commandId: string): Promise<boolean>;
  /** The appends after `sequence` (0: all of them), in order, with increasing
  sequence numbers. Required only for a dispatcher (it refuses to run on a
  store without it). */
  changesSince?(sequence: number): Promise<ReadonlyArray<Change>>;
  /** ADR-0067: the appends after `sequence` that were recorded with a saga
  id, in order, with their events (the sequence numbers of `changesSince`).
  Required for requests that carry a saga id (a use case given one refuses to
  run on a store without it), and for a saga to read the store. */
  sagaChangesSince?(sequence: number): Promise<ReadonlyArray<SagaChange<E>>>;
}
"

def checkpointStore (m : Model) : String :=
  header m "Port: where a dispatcher remembers how far it got (ADR-0055). Implemented in the adapters layer." ++ "
export interface CheckpointStore {
  /** The sequence number up to which the dispatcher `name` has processed the
  changes of the event store (0: nothing yet). */
  load(name: string): Promise<number>;
  save(name: string, sequence: number): Promise<void>;
}
"

def dispatcher (m : Model) : String :=
  header m "Dispatcher: brings the read models up to date from the event store, apart from the commands (ADR-0055)." ++
  "import type { CheckpointStore } from \"./ports/checkpoint_store.js\";
import type { EventStore } from \"./ports/event_store.js\";
import type { ReadModelUpdater } from \"./read_models.js\";

export interface DispatchResult {
  /** Appends listed since the checkpoint. */
  readonly changes: number;
  /** The checkpoint after this round. */
  readonly checkpoint: number;
  /** False: an aggregate could not be brought up to date; the checkpoint
  stays before its change, and the next round tries again. */
  readonly current: boolean;
}

/** One round reads the appends after the checkpoint and catches up the read
models of every aggregate they name. It may run at any time, any number of
times, beside the commands and beside other dispatchers: catching up is
idempotent and a read model never goes back. The checkpoint moves only past
changes whose aggregate was caught up; after a crash a round repeats work, it
does not skip any. Scheduling the rounds is left to the caller. */
export class Dispatcher<E> {
  private readonly events: EventStore<E>;
  private readonly readModels: ReadModelUpdater;
  private readonly checkpoints: CheckpointStore;
  private readonly name: string;

  constructor(events: EventStore<E>, readModels: ReadModelUpdater, checkpoints: CheckpointStore, name: string = \"read-models\") {
    this.events = events;
    this.readModels = readModels;
    this.checkpoints = checkpoints;
    this.name = name;
  }

  async runOnce(): Promise<DispatchResult> {
    if (this.events.changesSince === undefined) throw new Error(\"the event store does not list its changes (changesSince is missing)\");
    const from = await this.checkpoints.load(this.name);
    const changes = await this.events.changesSince(from);
    const done = new Set<string>();
    let checkpoint = from;
    let current = true;
    for (const change of changes) {
      if (!done.has(change.aggregateId)) {
        let ok = false;
        try {
          ok = await this.readModels.catchUp(change.aggregateId);
        } catch {
          ok = false;
        }
        if (!ok) {
          current = false;
          break;
        }
        done.add(change.aggregateId);
      }
      checkpoint = change.sequence;
    }
    if (checkpoint !== from) await this.checkpoints.save(this.name, checkpoint);
    return { changes: changes.length, checkpoint, current };
  }
}
"

def inMemoryCheckpointStore (m : Model) : String :=
  header m "Gateway: a checkpoint store in memory (tests, examples). Replace it with a database adapter." ++
  "import type { CheckpointStore } from \"../../application/ports/checkpoint_store.js\";

export class InMemoryCheckpointStore implements CheckpointStore {
  private readonly checkpoints = new Map<string, number>();

  async load(name: string): Promise<number> {
    return this.checkpoints.get(name) ?? 0;
  }

  async save(name: string, sequence: number): Promise<void> {
    this.checkpoints.set(name, sequence);
  }
}
"

def commandHandler (m : Model) (info : TSApi.Info) (decide replay : String) : String :=
  let proj := !m.readModels.isEmpty
  header m "The application rule shared by every command use case." ++ s!"import * as domain from \"../domain/{m.stem}.js\";
import type \{ EventStore } from \"./ports/event_store.js\";
" ++ (if proj then "import type { ReadModelUpdater } from \"./read_models.js\";\n" else "") ++ s!"
export type State = {ty info m.state};
export type Command = {ty info m.command};
export type Event = {ty info m.event};
export type DomainError = {ty info m.error};
" ++ "
/** Recording a refusal (ADR-0067) needs a command id and a store that records refusals. */
function checkRefusals(store: EventStore<Event>, commandId: string | undefined): void {
  if (commandId === undefined) throw new Error(\"recording a refusal needs a command id\");
  if (store.refuse === undefined || store.isRefused === undefined)
    throw new Error(\"the event store does not record refusals (refuse or isRefused is missing)\");
}

/** What a command use case reports to its output port. */
export type CommandOutputData =
  | { readonly kind: \"accepted\"; readonly aggregateId: string; readonly events: ReadonlyArray<Event>; readonly state: State; readonly version: number" ++ (if proj then "; readonly readModelsCurrent: boolean" else "") ++ " }
  /** `recorded`: the refusal is recorded with the command id (ADR-0067). */
  | { readonly kind: \"rejected\"; readonly aggregateId: string; readonly error: DomainError; readonly recorded?: true }
  | { readonly kind: \"conflict\"; readonly aggregateId: string; readonly expectedVersion: number; readonly actualVersion: number }
  /** The command id was already refused (ADR-0067): nothing was decided now. */
  | { readonly kind: \"duplicateRejected\"; readonly aggregateId: string }
  /** The command id was already applied: nothing was appended now; `events` are what it appended then. */
  | { readonly kind: \"duplicate\"; readonly aggregateId: string; readonly events: ReadonlyArray<Event>" ++ (if proj then "; readonly readModelsCurrent: boolean" else "") ++ " };

" ++ (if proj then "/** A re-sent command changes nothing; it is a good moment to bring the read
models up to date (the first attempt may have stopped before doing so). */
async function duplicate(projector: ReadModelUpdater, aggregateId: string, events: ReadonlyArray<Event>): Promise<CommandOutputData> {
  let readModelsCurrent = false;
  try {
    readModelsCurrent = await projector.catchUp(aggregateId);
  } catch {
    readModelsCurrent = false;
  }
  return { kind: \"duplicate\", aggregateId, events, readModelsCurrent };
}

/** Load the history, replay it, let the domain decide, append the new events,
update the read models. With a `commandId`, a command that was already
applied is answered as a duplicate and applied at most once. */
export async function execute(store: EventStore<Event>, projector: ReadModelUpdater, aggregateId: string, command: Command, commandId?: string, recordRefusal?: boolean, sagaId?: string): Promise<CommandOutputData> {
  if (recordRefusal === true) checkRefusals(store, commandId);
  if (sagaId !== undefined && store.sagaChangesSince === undefined) throw new Error(\"the event store does not record saga ids (sagaChangesSince is missing)\");
  if (commandId !== undefined) {
    // an adapter without command ids would silently apply a re-sent command twice
    if (store.findCommand === undefined) throw new Error(\"the event store does not support command ids (findCommand is missing)\");
    const prior = await store.findCommand(aggregateId, commandId);
    if (prior !== undefined) return duplicate(projector, aggregateId, prior);
    if (store.isRefused !== undefined && (await store.isRefused(aggregateId, commandId))) return { kind: \"duplicateRejected\", aggregateId };
  }
" else "/** Load the history, replay it, let the domain decide, append the new events.
With a `commandId`, a command that was already applied is answered as a
duplicate and applied at most once. */
export async function execute(store: EventStore<Event>, aggregateId: string, command: Command, commandId?: string, recordRefusal?: boolean, sagaId?: string): Promise<CommandOutputData> {
  if (recordRefusal === true) checkRefusals(store, commandId);
  if (sagaId !== undefined && store.sagaChangesSince === undefined) throw new Error(\"the event store does not record saga ids (sagaChangesSince is missing)\");
  if (commandId !== undefined) {
    // an adapter without command ids would silently apply a re-sent command twice
    if (store.findCommand === undefined) throw new Error(\"the event store does not support command ids (findCommand is missing)\");
    const prior = await store.findCommand(aggregateId, commandId);
    if (prior !== undefined) return { kind: \"duplicate\", aggregateId, events: prior };
    if (store.isRefused !== undefined && (await store.isRefused(aggregateId, commandId))) return { kind: \"duplicateRejected\", aggregateId };
  }
") ++ "  const stream = await store.load(aggregateId);
" ++ s!"  const decision = domain.{decide}(domain.{replay}(stream.events), command);
" ++ "  if (decision._tag === \"Error\") {
    if (recordRefusal !== true || commandId === undefined || store.refuse === undefined) return { kind: \"rejected\", aggregateId, error: decision.error };
    // ADR-0067: a refusal that is not recorded can be followed by the same command being accepted
    const refused = await store.refuse(aggregateId, stream.version, commandId);
    if (refused.ok) return { kind: \"rejected\", aggregateId, error: decision.error, recorded: true };
" ++ (if proj then "    if (\"duplicate\" in refused) return duplicate(projector, aggregateId, refused.events);
" else "    if (\"duplicate\" in refused) return { kind: \"duplicate\", aggregateId, events: refused.events };
") ++ "    if (\"refused\" in refused) return { kind: \"duplicateRejected\", aggregateId };
    return { kind: \"conflict\", aggregateId, expectedVersion: stream.version, actualVersion: refused.actualVersion };
  }
  const appended = await store.append(aggregateId, stream.version, decision.value, commandId, sagaId);
  if (!appended.ok) {
" ++ (if proj then "    if (\"duplicate\" in appended) return duplicate(projector, aggregateId, appended.events);
" else "    if (\"duplicate\" in appended) return { kind: \"duplicate\", aggregateId, events: appended.events };
") ++ "    if (\"refused\" in appended) return { kind: \"duplicateRejected\", aggregateId };
    return { kind: \"conflict\", aggregateId, expectedVersion: stream.version, actualVersion: appended.actualVersion };
  }
" ++ (if proj then "  // The events are stored: a failure to update the read models must not turn the
  // accepted command into an error. The read models catch up on the next update.
  let readModelsCurrent = false;
  try {
    readModelsCurrent = await projector.project(aggregateId, stream.version, decision.value);
  } catch {
    readModelsCurrent = false;
  }
" else "") ++ s!"  const state = domain.{replay}([...stream.events, ...decision.value]);
" ++ "  return { kind: \"accepted\", aggregateId, events: decision.value, state, version: appended.version" ++ (if proj then ", readModelsCurrent" else "") ++ " };
}
"

def commandExpr (m : Model) (u : UseCase) : String :=
  match m.shape, m.command with
  | .variant, t =>
    "{ " ++ ", ".intercalate ((TSApi.tagField t ++ ": " ++ q u.name) :: u.fields.map fun (f, _) => s!"{f}: input.{f}") ++ " }"
  | .kinded _, .named _ fs _ =>
    "{ " ++ ", ".intercalate (fs.map fun f => if f == "kind" then "kind: " ++ q u.name else s!"{f}: input.{f}") ++ " }"
  | .enum, _ => q u.name
  | _, _ => "input.command"

def useCase (m : Model) (info : TSApi.Info) (u : UseCase) : String :=
  let P := capFirst u.name
  let fieldLines := u.fields.map fun (f, t) => s!"  readonly {f}: {ty info t};"
  let usesDomain := fieldLines.any fun l => (l.splitOn "domain.").length > 1
  let proj := !m.readModels.isEmpty
  header m s!"Use case {u.name}: input data, ports and interactor." ++
  (if usesDomain then s!"import type * as domain from \"../../domain/{m.stem}.js\";\n" else "") ++
  "import * as handler from \"../command_handler.js\";\nimport type { EventStore } from \"../ports/event_store.js\";\n" ++
  (if proj then "import type { ReadModelUpdater } from \"../read_models.js\";\n" else "") ++ "\n" ++
  s!"export interface {P}InputData \{\n  readonly {m.idKey}: string;\n" ++ String.join (fieldLines.map (· ++ "\n")) ++
  s!"  /** Identifies this command, so that sending it again applies it at most once. */\n  readonly {m.cmdIdKey}?: string;\n" ++
  s!"  /** Record a refusal with the command id (ADR-0067: commands a saga sends). */\n  readonly {m.refusalKey}?: boolean;\n" ++
  s!"  /** The saga to tell about the events (ADR-0067): recorded with the append. */\n  readonly {m.sagaKey}?: string;\n}\n\n" ++
  s!"export type {P}OutputData = handler.CommandOutputData;\n\n" ++
  s!"/** Input port: what the controller calls. */\nexport interface {P}InputPort \{\n  handle(input: {P}InputData): Promise<void>;\n}\n\n" ++
  s!"/** Output port: implemented by the presenter. */\nexport interface {P}OutputPort \{\n  complete(output: {P}OutputData): void;\n}\n\n" ++
  s!"export class {P}Interactor implements {P}InputPort \{\n  private readonly store: EventStore<handler.Event>;\n" ++
  (if proj then "  private readonly projector: ReadModelUpdater;\n" else "") ++ s!"  private readonly output: {P}OutputPort;\n\n" ++
  s!"  constructor(store: EventStore<handler.Event>, {if proj then "projector: ReadModelUpdater, " else ""}output: {P}OutputPort) \{\n    this.store = store;\n" ++
  (if proj then "    this.projector = projector;\n" else "") ++ "    this.output = output;\n  }\n\n" ++
  s!"  async handle(input: {P}InputData): Promise<void> \{\n    const command: handler.Command = {commandExpr m u};\n" ++
  s!"    this.output.complete(await handler.execute(this.store, {if proj then "this.projector, " else ""}input.{m.idKey}, command, input.{m.cmdIdKey}, input.{m.refusalKey}, input.{m.sagaKey}));\n  }\n}\n"

/-! ### Query side (ADR-0048) -/

def readModelStore (m : Model) : String :=
  header m "Port: where the read models live. Implemented in the adapters layer." ++ "
/** A read model of one aggregate and how many of its events it has seen. */
export interface ReadModelSnapshot<M> {
  readonly model: M;
  readonly position: number;
}

/** What a store holds for one aggregate (ADR-0059). */
export interface StoredReadModel<M> {
  /** How many times the read model of the aggregate was discarded (0: never). */
  readonly generation: number;
  /** `undefined`: no event of the aggregate has been applied in this generation yet. */
  readonly snapshot: ReadModelSnapshot<M> | undefined;
}

export interface ReadModelStore<M> {
  /** The generation and the snapshot as they are stored at one moment (if
  they are read apart, the generation first). */
  load(aggregateId: string): Promise<StoredReadModel<M>>;
  /** Stores `snapshot` only if the stored read model is still in
  `expectedGeneration` and at `expectedPosition` (0: nothing stored in this
  generation yet), the two as `load` answered them. Returns false, storing
  nothing, otherwise: another writer got in first (an older projection never
  overwrites a newer one), or the read model was discarded since it was read
  (what was read before a rebuild is never saved after it). The model and
  its position are stored together. If a save can be torn, or the stored
  read model is damaged in any other way, catching up does not repair it
  (the position is trusted): rebuild it (`Projector.rebuild`: discard it and
  catch up from the first event). */
  save(aggregateId: string, expectedGeneration: number, expectedPosition: number, snapshot: ReadModelSnapshot<M>): Promise<boolean>;
  /** Removes the stored read model of the aggregate, whatever it is, and
  starts its next generation: `load` then answers the generation it had plus
  one and no snapshot. The generation never goes back, also for an aggregate
  nothing was stored for. Required only to rebuild a read model (ADR-0058;
  `Projector.rebuild` refuses a store without it); a store without it is
  always in generation 0. */
  discard?(aggregateId: string): Promise<void>;
}
"

def inMemoryReadModelStore (m : Model) : String :=
  header m "Gateway: a read model store in memory (tests, examples). Replace it with a database adapter." ++
  "import type { ReadModelSnapshot, ReadModelStore, StoredReadModel } from \"../../application/ports/read_model_store.js\";

export class InMemoryReadModelStore<M> implements ReadModelStore<M> {
  private readonly snapshots = new Map<string, ReadModelSnapshot<M>>();
  private readonly generations = new Map<string, number>();

  async load(aggregateId: string): Promise<StoredReadModel<M>> {
    return { generation: this.generations.get(aggregateId) ?? 0, snapshot: this.snapshots.get(aggregateId) };
  }

  async save(aggregateId: string, expectedGeneration: number, expectedPosition: number, snapshot: ReadModelSnapshot<M>): Promise<boolean> {
    if ((this.generations.get(aggregateId) ?? 0) !== expectedGeneration) return false;
    if ((this.snapshots.get(aggregateId)?.position ?? 0) !== expectedPosition) return false;
    this.snapshots.set(aggregateId, snapshot);
    return true;
  }

  async discard(aggregateId: string): Promise<void> {
    this.snapshots.delete(aggregateId);
    this.generations.set(aggregateId, (this.generations.get(aggregateId) ?? 0) + 1);
  }
}
"

/-- Read model types, their stores and the projector. `nm` gives the façade
name of a definition. -/
def readModels (m : Model) (info : TSApi.Info) (nm : String → String) : String :=
  header m "Read models: their types, their stores, and the projector that applies events to them." ++
  s!"import * as domain from \"../domain/{m.stem}.js\";\nimport type \{ EventStore } from \"./ports/event_store.js\";\nimport type \{ ReadModelStore } from \"./ports/read_model_store.js\";\n\n" ++
  s!"type Event = {ty info m.event};\n\n" ++
  String.join (m.readModels.map fun r => s!"export type {capFirst r.name}Model = {ty info r.ty};\n") ++
  "\n/** One store per read model. */\nexport interface ReadModelStores {\n" ++
  String.join (m.readModels.map fun r => s!"  readonly {r.name}: ReadModelStore<{capFirst r.name}Model>;\n") ++ "}\n" ++ "
/** One read model, one aggregate: apply `events` (appended when the stream
was at `fromVersion`). A read model that is not at that position catches up
from the event store instead, so a missed update repairs itself. The save is
conditional on the generation and the position read; when another writer got
in first, or the read model was discarded in between, the read model is read
again (a few times). Returns whether it is up to date. */
async function advance<M>(
  eventStore: EventStore<Event>,
  store: ReadModelStore<M>,
  initial: M,
  step: (model: M, event: Event) => M,
  aggregateId: string,
  fromVersion: number,
  events: ReadonlyArray<Event>,
): Promise<boolean> {
  for (let attempt = 0; attempt < 3; attempt++) {
    const stored = await store.load(aggregateId);
    const snapshot = stored.snapshot ?? { model: initial, position: 0 };
    const pending =
      attempt === 0 && snapshot.position === fromVersion ? events : (await eventStore.load(aggregateId)).events.slice(snapshot.position);
    if (pending.length === 0) return true;
    let model = snapshot.model;
    for (const event of pending) model = step(model, event);
    if (await store.save(aggregateId, stored.generation, snapshot.position, { model, position: snapshot.position + pending.length })) return true;
  }
  return false;
}

/** What the command side needs of the read models. */
export interface ReadModelUpdater {
  project(aggregateId: string, fromVersion: number, events: ReadonlyArray<Event>): Promise<boolean>;
  catchUp(aggregateId: string): Promise<boolean>;
}

/** Leaves the read models to a dispatcher (ADR-0055): the command side does
not update them, and reports them as not current. */
export const deferred: ReadModelUpdater = {
  project: async () => false,
  catchUp: async () => false,
};

/** Keeps the read models up to date. The command side calls `project` after
it appended events; a transport that delivers events later can call it too,
with the version the stream had before the append and the events appended.
Such notifications may arrive in any order, more than once, or not at all:
one that does not fit a read model's position is not applied to it (that
read model catches up from the event store instead), so nothing is applied
twice or out of order. `project` and `catchUp` return whether every read
model is up to date. */
export class Projector implements ReadModelUpdater {
  private readonly events: EventStore<Event>;
  private readonly stores: ReadModelStores;

  constructor(events: EventStore<Event>, stores: ReadModelStores) {
    this.events = events;
    this.stores = stores;
  }

  async project(aggregateId: string, fromVersion: number, events: ReadonlyArray<Event>): Promise<boolean> {
    let current = true;
" ++ String.join (m.readModels.map fun r =>
    s!"    current = (await advance(this.events, this.stores.{r.name}, domain.{nm r.initialId}, (model, event) => domain.{nm r.applyId}(model, event), aggregateId, fromVersion, events)) && current;\n") ++
  "    return current;
  }

  /** Brings the read models of the aggregate up to date from the event store
  (after a failure). It trusts the stored position: it does not repair a
  damaged read model. */
  catchUp(aggregateId: string): Promise<boolean> {
    return this.project(aggregateId, -1, []);
  }

  /** The discard of every read model store; throws, before anything is
  discarded, when a store has none. */
  private discards(): ReadonlyArray<(aggregateId: string) => Promise<void>> {
    const stores: ReadonlyArray<{ discard?(aggregateId: string): Promise<void> }> = [" ++ ", ".intercalate (m.readModels.map fun r => s!"this.stores.{r.name}") ++ "];
    return stores.map((store) => {
      if (store.discard === undefined) throw new Error(\"a read model store cannot discard a read model (discard is missing)\");
      return (aggregateId: string) => store.discard!(aggregateId);
    });
  }

  /** Rebuilds the read models of the aggregate (ADR-0058): discards what is
  stored, whatever it is, and catches up from the first event. Afterwards the
  read models are the projection of the whole stream (if nobody else wrote in
  between). Whatever still holds a snapshot read before the rebuild cannot
  save it: discarding starts a new generation (ADR-0059). Returns whether
  every read model is up to date.

  The events are read before anything is discarded: when they cannot be read
  (the event store throws, for instance on a stored event this layer's event
  type cannot read), the read models are left as they were and the error is
  thrown. */
  async rebuild(aggregateId: string): Promise<boolean> {
    const discards = this.discards();
    await this.events.load(aggregateId);
    for (const discard of discards) await discard(aggregateId);
    return this.catchUp(aggregateId);
  }

  /** Rebuilds the read models of every aggregate the event store lists. An
  aggregate whose rebuild throws does not stop the others: its read models
  are left as they were (see `rebuild`), and once every aggregate has been
  tried an error naming the aggregates that failed is thrown. */
  async rebuildAll(): Promise<{ readonly aggregates: number; readonly current: boolean }> {
    if (this.events.changesSince === undefined) throw new Error(\"the event store does not list its changes (changesSince is missing)\");
    this.discards();
    const ids = new Set((await this.events.changesSince(0)).map((change) => change.aggregateId));
    let current = true;
    const failed: string[] = [];
    let first: unknown = undefined;
    for (const id of ids) {
      try {
        current = (await this.rebuild(id)) && current;
      } catch (error) {
        if (failed.length === 0) first = error;
        failed.push(id);
      }
    }
    if (failed.length > 0)
      throw new Error(`could not rebuild the read models of ${failed.length} of ${ids.size} aggregates (left as they were): ${failed.join(\", \")}; the first error: ${first instanceof Error ? first.message : String(first)}`);
    return { aggregates: ids.size, current };
  }
}
"

def query (m : Model) (info : TSApi.Info) (nm : String → String) (r : ReadModel) (x : Query) : String :=
  let P := capFirst x.name
  let args := String.join (x.fields.map fun (f, _) => s!", input.{f}")
  header m s!"Query {x.name} on the read model {r.name}: input data, ports and interactor." ++
  s!"import * as domain from \"../../domain/{m.stem}.js\";\nimport type \{ ReadModelStore } from \"../ports/read_model_store.js\";\nimport type * as models from \"../read_models.js\";\n\n" ++
  s!"export interface {P}InputData \{\n  readonly {m.idKey}: string;\n" ++ String.join (x.fields.map fun (f, t) => s!"  readonly {f}: {ty info t};\n") ++ "}\n\n" ++
  s!"export interface {P}OutputData \{\n  readonly aggregateId: string;\n  /** How many events of the aggregate the read model had seen. */\n  readonly position: number;\n  readonly result: {ty info x.result};\n}\n\n" ++
  s!"/** Input port: what the controller calls. */\nexport interface {P}InputPort \{\n  handle(input: {P}InputData): Promise<void>;\n}\n\n" ++
  s!"/** Output port: implemented by the presenter. */\nexport interface {P}OutputPort \{\n  complete(output: {P}OutputData): void;\n}\n\n" ++
  s!"export class {P}Interactor implements {P}InputPort \{\n  private readonly store: ReadModelStore<models.{capFirst r.name}Model>;\n  private readonly output: {P}OutputPort;\n\n" ++
  s!"  constructor(store: ReadModelStore<models.{capFirst r.name}Model>, output: {P}OutputPort) \{\n    this.store = store;\n    this.output = output;\n  }\n\n" ++
  s!"  async handle(input: {P}InputData): Promise<void> \{\n    const snapshot = (await this.store.load(input.{m.idKey})).snapshot ?? \{ model: domain.{nm r.initialId}, position: 0 };\n" ++
  s!"    const result = domain.{nm x.defId}(snapshot.model{args});\n" ++
  s!"    this.output.complete(\{ aggregateId: input.{m.idKey}, position: snapshot.position, result });\n  }\n}\n"

def schema (m : Model) : String :=
  header m "Plain JSON shapes of the requests and of the view model's parts." ++
  "import type { PlainDesc, RecordDesc } from \"./plain_json.js\";\n\n" ++
  s!"/** The request field holding the aggregate id. */\nexport const idField = {q m.idKey};\n\n" ++
  s!"/** The optional request field of a command holding its command id. */\nexport const commandIdField = {q m.cmdIdKey};\n\n" ++
  s!"/** The optional request field of a command asking to record a refusal (ADR-0067). */\nexport const refusalField = {q m.refusalKey};\n\n" ++
  s!"/** The optional request field of a command holding the saga id recorded with its events (ADR-0067). */\nexport const sagaField = {q m.sagaKey};\n\n" ++
  s!"export const state: PlainDesc = {desc m.state};\n\nexport const event: PlainDesc = {desc m.event};\n\nexport const error: PlainDesc = {desc m.error};\n" ++
  (if m.schemas.isEmpty then "" else
    "\n/** The event schema versions (`event_schemas`) up to this layer's event type, the\nlast one (ADR-0062): stored events of an earlier version are read with its\nshape and upcast. */\nexport const eventSchemas: ReadonlyArray<PlainDesc> = [\n" ++
    String.join (m.schemas.map fun t => s!"  {desc t},\n") ++ "];\n") ++
  String.join (m.useCases.map fun u =>
    s!"\n/** Input fields of use case {u.name} (the request also carries {q m.idKey}). */\nexport const {u.name}Input: RecordDesc = {recDesc u.fields};\n") ++
  String.join (m.queries.map fun (_, x) =>
    s!"\n/** Input fields and result of query {x.name}. */\nexport const {x.name}Input: RecordDesc = {recDesc x.fields};\nexport const {x.name}Result: PlainDesc = {desc x.result};\n") ++
  (if m.readModels.isEmpty then "" else "\n/** The read models themselves (to show or compare them; queries have their own results). */\nexport const readModels: { readonly [name: string]: PlainDesc } = {\n" ++
    String.join (m.readModels.map fun r => s!"  {r.name}: {desc r.ty},\n") ++ "};\n")

def presenter (m : Model) : String :=
  let S := pascalStem m.stem
  header m "Presenter: the output port of every use case; output data -> view model (plain JSON)." ++
  "import type * as handler from \"../../application/command_handler.js\";
" ++ (if m.readModels.isEmpty then "import { toPlain, type JsonValue } from \"../plain_json.js\";" else "import { toPlain, type JsonValue, type PlainDesc } from \"../plain_json.js\";") ++ "
import * as schema from \"../schema.js\";

export type ViewModel =
  | { readonly status: \"accepted\"; readonly aggregateId: string; readonly version: number; readonly events: ReadonlyArray<JsonValue>; readonly state: JsonValue" ++ (if m.readModels.isEmpty then "" else "; readonly readModelsCurrent: boolean") ++ " }
  | { readonly status: \"rejected\"; readonly aggregateId: string; readonly error: JsonValue; readonly recorded?: true }
  | { readonly status: \"duplicateRejected\"; readonly aggregateId: string }
  | { readonly status: \"conflict\"; readonly aggregateId: string; readonly expectedVersion: number; readonly actualVersion: number }
  | { readonly status: \"duplicate\"; readonly aggregateId: string; readonly events: ReadonlyArray<JsonValue>" ++ (if m.readModels.isEmpty then "" else "; readonly readModelsCurrent: boolean") ++ " }
" ++ (if m.readModels.isEmpty then "" else "  | { readonly status: \"ok\"; readonly aggregateId: string; readonly position: number; readonly result: JsonValue }\n") ++
  "  | { readonly status: \"invalid\"; readonly message: string };

/** One presenter per request: it holds the view model of that request. */
" ++ s!"export class {S}Presenter \{" ++ "
  private result: ViewModel | undefined = undefined;

  complete(output: handler.CommandOutputData): void {
    switch (output.kind) {
      case \"accepted\":
        this.result = {
          status: \"accepted\",
          aggregateId: output.aggregateId,
          version: output.version,
          events: output.events.map((e) => toPlain(schema.event, e)),
          state: toPlain(schema.state, output.state)," ++ (if m.readModels.isEmpty then "" else "\n          readModelsCurrent: output.readModelsCurrent,") ++ "
        };
        return;
      case \"rejected\":
        this.result = output.recorded === true
          ? { status: \"rejected\", aggregateId: output.aggregateId, error: toPlain(schema.error, output.error), recorded: true }
          : { status: \"rejected\", aggregateId: output.aggregateId, error: toPlain(schema.error, output.error) };
        return;
      case \"duplicateRejected\":
        this.result = { status: \"duplicateRejected\", aggregateId: output.aggregateId };
        return;
      case \"conflict\":
        this.result = { status: \"conflict\", aggregateId: output.aggregateId, expectedVersion: output.expectedVersion, actualVersion: output.actualVersion };
        return;
      case \"duplicate\":
        this.result = {
          status: \"duplicate\",
          aggregateId: output.aggregateId,
          events: output.events.map((e) => toPlain(schema.event, e))," ++ (if m.readModels.isEmpty then "" else "\n          readModelsCurrent: output.readModelsCurrent,") ++ "
        };
        return;
    }
  }

  viewModel(): ViewModel {
    if (this.result === undefined) throw new Error(\"no output was presented\");
    return this.result;
  }
}
" ++ (if m.readModels.isEmpty then "" else "
/** Presenter of a query (one per request): the result -> view model. */
" ++ s!"export class {S}QueryPresenter \{" ++ "
  private readonly desc: PlainDesc;
  private result: ViewModel | undefined = undefined;

  constructor(desc: PlainDesc) {
    this.desc = desc;
  }

  complete(output: { readonly aggregateId: string; readonly position: number; readonly result: unknown }): void {
    this.result = { status: \"ok\", aggregateId: output.aggregateId, position: output.position, result: toPlain(this.desc, output.result) };
  }

  viewModel(): ViewModel {
    if (this.result === undefined) throw new Error(\"no output was presented\");
    return this.result;
  }
}
")

def controller (m : Model) : String :=
  let S := pascalStem m.stem
  let imports := m.useCases.map fun u =>
    let P := capFirst u.name
    s!"import type \{ {P}InputData, {P}InputPort, {P}OutputPort } from \"../../application/usecases/{snake u.name}.js\";\n"
  let factories := m.useCases.map fun u =>
    s!"  readonly {u.name}: (output: {capFirst u.name}OutputPort) => {capFirst u.name}InputPort;\n"
  let methods := m.useCases.map fun u =>
    let keys := ", ".intercalate ((m.idKey :: u.fields.map (·.1)))
    s!"  /** Use case {u.name}. `request` is parsed JSON: \{ {keys} }. */\n  {method u.name}(request: unknown): Promise<ViewModel> \{\n" ++
    s!"    return run(schema.{u.name}Input, request, (input, presenter) => this.useCases.{u.name}(presenter).handle(input as unknown as {capFirst u.name}InputData));\n  }\n\n"
  let qs := m.queries.map (·.2)
  let hasQ := !m.readModels.isEmpty
  let imports := imports ++ qs.map fun x =>
    let P := capFirst x.name
    s!"import type \{ {P}InputData, {P}InputPort, {P}OutputPort } from \"../../application/queries/{snake x.name}.js\";\n"
  let factories := factories ++ qs.map fun x =>
    s!"  readonly {x.name}: (output: {capFirst x.name}OutputPort) => {capFirst x.name}InputPort;\n"
  let methods := methods ++ m.queries.map fun (r, x) =>
    let keys := ", ".intercalate ((m.idKey :: x.fields.map (·.1)))
    s!"  /** Query {x.name} on the read model {r.name}. `request` is parsed JSON: \{ {keys} }. */\n  {method x.name}(request: unknown): Promise<ViewModel> \{\n" ++
    s!"    return runQuery(schema.{x.name}Input, schema.{x.name}Result, request, (input, presenter) => this.useCases.{x.name}(presenter).handle(input as unknown as {capFirst x.name}InputData));\n  }\n\n"
  let cases := (m.useCases.map (·.name) ++ qs.map (·.name)).map fun n => s!"      case {q n}:\n        return this.{method n}(request);\n"
  header m "Controller: plain JSON request -> input data -> input port; returns the presenter's view model." ++
  String.join imports ++
  (if hasQ then "import { parseRequest, type PlainDesc, type RecordDesc } from \"../plain_json.js\";\n" else "import { parseRequest, type RecordDesc } from \"../plain_json.js\";\n") ++
  s!"import \{ {S}Presenter, {if hasQ then S ++ "QueryPresenter, " else ""}type ViewModel } from \"../presenters/{m.stem}_presenter.js\";\n" ++
  "import * as schema from \"../schema.js\";\n\n" ++
  "/** How the controller gets a use case wired to the presenter of one request. */\nexport interface UseCases {\n" ++
  String.join factories ++ "}\n\n" ++
  s!"export const useCaseNames: ReadonlyArray<string> = {strs (m.useCases.map (·.name))};\n\n" ++
  (if hasQ then s!"export const queryNames: ReadonlyArray<string> = {strs (qs.map (·.name))};\n\n" ++
    s!"async function runQuery(desc: RecordDesc, result: PlainDesc, request: unknown, call: (input: Record<string, unknown>, presenter: {S}QueryPresenter) => Promise<void>): Promise<ViewModel> \{\n" ++
    "  const parsed = parseRequest(schema.idField, desc, request);\n  if (!parsed.ok) return { status: \"invalid\", message: parsed.message };\n" ++
    s!"  const presenter = new {S}QueryPresenter(result);\n  await call(parsed.value, presenter);\n  return presenter.viewModel();\n}\n\n" else "") ++
  s!"async function run(desc: RecordDesc, request: unknown, call: (input: Record<string, unknown>, presenter: {S}Presenter) => Promise<void>): Promise<ViewModel> \{\n" ++
  "  const parsed = parseRequest(schema.idField, desc, request, schema.commandIdField, schema.refusalField, schema.sagaField);\n  if (!parsed.ok) return { status: \"invalid\", message: parsed.message };\n" ++
  s!"  const presenter = new {S}Presenter();\n  await call(parsed.value, presenter);\n  return presenter.viewModel();\n}\n\n" ++
  s!"export class {S}Controller \{\n  private readonly useCases: UseCases;\n\n  constructor(useCases: UseCases) \{\n    this.useCases = useCases;\n  }\n\n" ++
  String.join methods ++
  "  /** Routes by use case or query name (for a transport that carries the name as data). */\n" ++
  "  async dispatch(useCase: string, request: unknown): Promise<ViewModel> {\n    switch (useCase) {\n" ++ String.join cases ++
  "      default:\n        return { status: \"invalid\", message: `unknown use case: ${useCase}` };\n    }\n  }\n}\n"

def inMemoryEventStore (m : Model) : String :=
  header m "Gateway: an event store in memory (tests, examples). Replace it with a database adapter." ++
  "import type { AppendResult, Change, EventStore, EventStream, SagaChange } from \"../../application/ports/event_store.js\";

export class InMemoryEventStore<E> implements EventStore<E> {
  private readonly streams = new Map<string, ReadonlyArray<E>>();
  /** Per aggregate: command id -> the events that command appended. */
  private readonly commands = new Map<string, Map<string, ReadonlyArray<E>>>();
  /** Per aggregate: the command ids recorded as refused (ADR-0067). */
  private readonly refusals = new Map<string, Set<string>>();
  /** The aggregate of every append, in order (its sequence number is its place, from 1). */
  private readonly log: string[] = [];
  /** The appends recorded with a saga id (ADR-0067), in order. */
  private readonly sagaLog: SagaChange<E>[] = [];

  async load(aggregateId: string): Promise<EventStream<E>> {
    const events = this.streams.get(aggregateId) ?? [];
    return { events, version: events.length };
  }

  async append(aggregateId: string, expectedVersion: number, events: ReadonlyArray<E>, commandId?: string, sagaId?: string): Promise<AppendResult<E>> {
    const recorded = commandId === undefined ? undefined : this.commands.get(aggregateId)?.get(commandId);
    if (recorded !== undefined) return { ok: false, duplicate: true, events: recorded };
    if (commandId !== undefined && this.refusals.get(aggregateId)?.has(commandId) === true) return { ok: false, refused: true };
    const current = this.streams.get(aggregateId) ?? [];
    if (current.length !== expectedVersion) return { ok: false, actualVersion: current.length };
    const next = [...current, ...events];
    this.streams.set(aggregateId, next);
    this.log.push(aggregateId);
    if (sagaId !== undefined) this.sagaLog.push({ sequence: this.log.length, aggregateId, sagaId, version: expectedVersion, events: [...events] });
    if (commandId !== undefined) {
      const ofAggregate = this.commands.get(aggregateId) ?? new Map<string, ReadonlyArray<E>>();
      ofAggregate.set(commandId, [...events]);
      this.commands.set(aggregateId, ofAggregate);
    }
    return { ok: true, version: next.length };
  }

  async findCommand(aggregateId: string, commandId: string): Promise<ReadonlyArray<E> | undefined> {
    return this.commands.get(aggregateId)?.get(commandId);
  }

  async refuse(aggregateId: string, expectedVersion: number, commandId: string): Promise<AppendResult<E>> {
    const recorded = this.commands.get(aggregateId)?.get(commandId);
    if (recorded !== undefined) return { ok: false, duplicate: true, events: recorded };
    const ofAggregate = this.refusals.get(aggregateId) ?? new Set<string>();
    if (ofAggregate.has(commandId)) return { ok: false, refused: true };
    const current = this.streams.get(aggregateId) ?? [];
    if (current.length !== expectedVersion) return { ok: false, actualVersion: current.length };
    ofAggregate.add(commandId);
    this.refusals.set(aggregateId, ofAggregate);
    return { ok: true, version: current.length };
  }

  async isRefused(aggregateId: string, commandId: string): Promise<boolean> {
    return this.refusals.get(aggregateId)?.has(commandId) === true;
  }

  async changesSince(sequence: number): Promise<ReadonlyArray<Change>> {
    const from = Math.max(0, sequence);
    return this.log.slice(from).map((aggregateId, i) => ({ sequence: from + i + 1, aggregateId }));
  }

  async sagaChangesSince(sequence: number): Promise<ReadonlyArray<SagaChange<E>>> {
    return this.sagaLog.filter((change) => change.sequence > sequence);
  }
}
"

/-! ### SQLite gateways (ADR-0057): the same for every domain -/

def sqliteCommon (m : Model) : String :=
  header m "Gateways over SQLite: the handle they need, the tables, transactions (ADR-0057)." ++ (include_str "cleanarch/sqlite.ts")

def sqliteEventStore (m : Model) : String :=
  header m "Gateway: an event store over SQLite (ADR-0057)." ++ (include_str "cleanarch/sqlite_event_store.ts")

def sqliteReadModelStore (m : Model) : String :=
  header m "Gateway: a read model store over SQLite (ADR-0057)." ++ (include_str "cleanarch/sqlite_read_model_store.ts")

def sqliteCheckpointStore (m : Model) : String :=
  header m "Gateway: a checkpoint store over SQLite (ADR-0057)." ++ (include_str "cleanarch/sqlite_checkpoint_store.ts")

/-- The part of `main` that wires the SQLite gateways. ADR-0062: events are
stored with the version of their stored shape. Version 2, written now, is
`{"v": 2, "event": plain}`, the plain JSON of `adapters/schema` (constructors
and fields by name, so a changed event type does not read an old event as
another constructor). A value without a version is version 1, as earlier
layers stored it: the value format of the fixtures (the façade's codec of the
event type, `eventCodec`; constructors by position), or the plain JSON when
the event type has no codec. Read models, which can be rebuilt, are plain
JSON. -/
def sqliteWiring (m : Model) (info : TSApi.Info) (nm : String → String) (eventCodec : Option (String × String)) : String :=
  let hasQ := !m.readModels.isEmpty
  let k := m.schemas.length
  -- ADR-0065: the codec of each event schema's type (version 1 of the stored shape)
  let schemaCodecs : List (Option (String × String)) := m.schemas.map fun t =>
    ((info.aliases.find? (·.1 == t)).bind fun (_, a) => info.codecs.find? (·.1 == a)).map (·.2)
  let schemaDesc (n : String) : String := if k == 1 then "schema.event" else s!"(schema.eventSchemas[{n} - 1] as PlainDesc)"
  let v1 := match eventCodec with
    | some _ => "- A value without a version is version 1, as layers before ADR-0062 stored\n  it: the value format of the fixtures (the domain module's codec), where a\n  constructor is stored by its position only.\n"
    | none => "- A value without a version is version 1, as layers before ADR-0062 stored\n  it: the plain JSON of `adapters/schema`.\n"
  let readV1 := match eventCodec with
    | some (_, dec) =>
      s!"    const decoded = domain.{dec}(json);\n" ++
      "    if (decoded._tag !== \"Ok\") throw new Error(`a stored event (version 1) does not have the expected shape: ${decoded.error}`);\n    return decoded.value;\n"
    | none => "    return plainCodec<handler.Event>(schema.event).decode(json);\n"
  let unknown := "      throw new Error(`a stored event has a version or shape this layer does not know: ${JSON.stringify(json).slice(0, 200)}`);\n"
  let isVersioned := "    if (typeof json === \"object\" && json !== null && !Array.isArray(json) && typeof (json as { readonly v?: unknown }).v === \"number\") {\n" ++
    "      const o = json as { readonly [key: string]: unknown };\n"
  let codec :=
    if k == 0 then
      "\n/** The version of the stored shape of events written now (ADR-0062). */\nexport const STORED_EVENT_VERSION = 2;\n" ++
      "\n/** Events are stored with the version of their stored shape (ADR-0062).\n" ++
      "- Version 2 (written now): `{\"v\": 2, \"event\": ...}`, the event as the plain JSON\n  of `adapters/schema`: constructors and fields by name.\n" ++ v1 ++
      "A version this layer does not know is refused (version 3 is written by layers\nof domains that declare their event schemas). Use it in your own event store\nadapter too, so that a changed event type does not read your events as\nother ones. */\n" ++
      "export const storedEventCodec: Codec<handler.Event> = {\n  encode: (event) => ({ v: STORED_EVENT_VERSION, event: toPlain(schema.event, event) }),\n" ++
      "  decode: (json) => {\n" ++ isVersioned ++
      "      if (o[\"v\"] !== STORED_EVENT_VERSION || Object.keys(o).length !== 2 || !(\"event\" in o)) {\n" ++ unknown ++ "      }\n" ++
      "      return plainCodec<handler.Event>(schema.event).decode(o[\"event\"]);\n    }\n" ++ readV1 ++
      "  },\n};\n"
    else
      let steps := String.join ((List.range (k - 1)).map fun i =>
        s!"  if (version <= {i + 1}) event = domain.{nm m.upcastIds[i]!}(event as {ty info m.schemas[i]!});\n")
      let readV1Schema := match eventCodec with
        | some _ =>
          "  switch (n) {\n" ++
          String.join (schemaCodecs.zipIdx.map fun (c, i) => match c with
            | some (_, dec) =>
              s!"    case {i + 1}: \{\n      const decoded = domain.{dec}(json);\n" ++
              "      if (decoded._tag !== \"Ok\") throw new Error(`a stored event (version 1) does not have the shape of event schema ${n}: ${decoded.error}`);\n      return decoded.value;\n    }\n"
            | none => "") ++
          "  }\n  throw new Error(`a stored event of version 1 cannot be read in event schema ${n}: this layer has no codec of its type`);\n"
        | none => s!"  return plainCodec<unknown>({schemaDesc "n"}).decode(json);\n"
      "\n/** The version of the stored shape of events written now (ADR-0062). */\nexport const STORED_EVENT_VERSION = 3;\n" ++
      s!"\n/** The position of this layer's event type in the event schemas\n(`event_schemas`, from 1): the schema of the events written now. */\nexport const EVENT_SCHEMA = {k};\n" ++
      "\n/** The event schema the domain declares for the events stored without one\n(`legacy_event_schema`; ADR-0065); undefined: none declared. */\nexport const LEGACY_EVENT_SCHEMA: number | undefined = " ++ (match m.legacySchema with | some n => toString n | none => "undefined") ++ ";\n" ++
      "\n/** A stored event without an event schema (version 2, or version 1), read in\nevent schema `n` (1 to `EVENT_SCHEMA`; ADR-0065). */\nfunction readUnmarked(json: unknown, n: number): unknown {\n" ++
      "  if (typeof json === \"object\" && json !== null && !Array.isArray(json) && typeof (json as { readonly v?: unknown }).v === \"number\") {\n" ++
      "    const o = json as { readonly [key: string]: unknown };\n" ++
      s!"    if (o[\"v\"] === 2 && Object.keys(o).length === 2 && \"event\" in o) return plainCodec<unknown>({schemaDesc "n"}).decode(o[\"event\"]);\n" ++
      "    throw new Error(`a stored event has a version or shape this layer does not know: ${JSON.stringify(json).slice(0, 200)}`);\n  }\n" ++ readV1Schema ++ "}\n" ++
      "\n/** Whether a value stored without an event schema can be read in event schema\n`n` (ADR-0065: the schemas named when the database is refused). */\nfunction fitsUnmarked(json: unknown, n: number): boolean {\n  try {\n    readUnmarked(json, n);\n    return true;\n  } catch {\n    return false;\n  }\n}\n" ++
      "\n/** Events are stored with the version of their stored shape (ADR-0062).\n" ++
      "- Version 3 (written now): `{\"v\": 3, \"schema\": EVENT_SCHEMA, \"event\": ...}`, the\n  event as the plain JSON of `adapters/schema` (constructors and fields by\n  name) and the event schema it was written in. An event of an earlier schema\n  is read with that schema's shape and upcast to this layer's (the upcasts of\n  the spec, whose compatibility is proved there). A later schema is refused.\n" ++
      "- Version 2: `{\"v\": 2, \"event\": ...}` (layers that did not know the event\n  schemas), and version 1, carry no event schema: they are read in event schema\n  `legacy` and upcast (ADR-0065; 0: the database has no such events, and one is\n  refused).\n" ++ v1 ++
      "A version this layer does not know is refused. Use it in your own event store\nadapter too, so that a changed event type does not read your events as other\nones: `legacy` is the schema of the events stored without one (the generated\nSQLite stores record it in the database when they open it; see\n`checkEventSchemas`). */\n" ++
      "export function storedEventCodecFor(legacy: number): Codec<handler.Event> {\n  return {\n    encode: (event) => ({ v: STORED_EVENT_VERSION, schema: EVENT_SCHEMA, event: toPlain(schema.event, event) }),\n" ++
      "    decode: (json) => {\n  " ++ isVersioned.replace "\n    " "\n      " ++
      "        const n = o[\"schema\"];\n" ++
      "        if (o[\"v\"] === STORED_EVENT_VERSION && Object.keys(o).length === 3 && \"event\" in o && typeof n === \"number\" && Number.isInteger(n) && n >= 1 && n <= EVENT_SCHEMA) {\n" ++
      (if k == 1 then "          return plainCodec<handler.Event>(schema.event).decode(o[\"event\"]);\n        }\n"
       else "          return upcastStoredEvent(n, plainCodec<unknown>(schema.eventSchemas[n - 1] as PlainDesc).decode(o[\"event\"]));\n        }\n") ++
      "        if (o[\"v\"] !== 2) {\n          throw new Error(`a stored event has a version or shape this layer does not know: ${JSON.stringify(json).slice(0, 200)}`);\n        }\n      }\n" ++
      "      if (legacy === 0) throw new Error(\"a stored event has no event schema, and the database records that it has no such events (ADR-0065): it was written after a layer that declares the event schemas used the database\");\n" ++
      (if k == 1 then "      return readUnmarked(json, legacy) as handler.Event;\n"
       else "      return upcastStoredEvent(legacy, readUnmarked(json, legacy));\n") ++
      "    },\n  };\n}\n" ++
      "\n/** The codec of stored events (see `storedEventCodecFor`) reading events stored\nwithout an event schema in the schema declared for them (`LEGACY_EVENT_SCHEMA`),\nelse as this layer's event type. */\nexport const storedEventCodec: Codec<handler.Event> = storedEventCodecFor(LEGACY_EVENT_SCHEMA ?? EVENT_SCHEMA);\n" ++
      (if k == 1 then "" else
        "\n/** An event of schema `version` upcast to this layer's (ADR-0062). */\nfunction upcastStoredEvent(version: number, value: unknown): handler.Event {\n  let event = value;\n" ++
        steps ++ "  return event as handler.Event;\n}\n")
  codec ++
  "\nfunction plainCodec<T>(desc: PlainDesc): Codec<T> {\n  return {\n    encode: (value) => toPlain(desc, value),\n" ++
  "    decode: (json) => {\n      const parsed = fromPlain(desc, json);\n      if (!parsed.ok) throw new Error(`a stored value does not have the expected shape: ${parsed.message}`);\n      return parsed.value as T;\n    },\n  };\n}\n\n" ++
  "/** The event schema versions this layer knows (ADR-0062): versions 1 to\n" ++
  "`EVENT_SCHEMA` of the domain's `event_schemas`, with their fingerprints (the\nSHA-256 of the JSON of each IR type, as in `domainc-manifest.json`). Empty: the\ndomain declares no event schemas. `sqliteStores` records them in the database\nand refuses a database recorded with others (`checkEventSchemas`). */\n" ++
  "export const EVENT_SCHEMA_FINGERPRINTS: ReadonlyArray<EventSchemaFingerprint> = [" ++
  (if m.schemas.isEmpty then "];\n\n" else "\n" ++ String.join ((m.schemaNames.zip m.schemaFingerprints).zipIdx.map fun ((n, h), i) =>
    s!"  \{ version: {i + 1}, type: {q n}, sha256: {q h} },\n") ++ "];\n\n") ++
  "export interface SqliteStores {\n  readonly events: SqliteEventStore<handler.Event>;\n" ++
  (if hasQ then "  readonly readModels: ReadModelStores;\n  readonly checkpoints: SqliteCheckpointStore;\n" else "") ++
  (if k == 0 then "" else "  /** The event schema of the events stored without one, and how it was decided\n  (ADR-0065; see `checkStoredEvents`). */\n  readonly legacyEventSchema: LegacyEventSchema;\n") ++ "}\n\n" ++
  "/** The stores over a SQLite database (ADR-0057): pass them to `createController`" ++ (if hasQ then "\nand `createDispatcher`" else "") ++ ". Creates the tables that do not exist yet, and\nchecks the event schemas recorded in the database (`EVENT_SCHEMA_FINGERPRINTS`;\nthrows when they are not this layer's). `db` is a `DatabaseSync` of\n`node:sqlite` or anything of that shape; open it with a busy timeout." ++ (if hasQ then " Read models are stored as the plain JSON of `adapters/schema`." else "") ++ " */\n" ++
  "export function sqliteStores(db: SqliteDatabase): SqliteStores {\n  createSchema(db);\n" ++
  (if k == 0 then "  checkEventSchemas(db, EVENT_SCHEMA_FINGERPRINTS);\n  return {\n    events: new SqliteEventStore<handler.Event>(db, storedEventCodec),\n"
   else "  let decided: LegacyEventSchema[\"decided\"] = \"recorded\";\n" ++
     "  const legacy = checkEventSchemas(db, EVENT_SCHEMA_FINGERPRINTS, {\n    declared: LEGACY_EVENT_SCHEMA,\n    fits: fitsUnmarked,\n    decided: (how) => {\n      decided = how;\n    },\n  });\n" ++
     "  return {\n    events: new SqliteEventStore<handler.Event>(db, storedEventCodecFor(legacy)),\n    legacyEventSchema: { schema: legacy, decided },\n") ++
  (if hasQ then "    readModels: {\n" ++
    String.join (m.readModels.map fun r => s!"      {r.name}: new SqliteReadModelStore(db, {q r.name}, plainCodec(schema.readModels[{q r.name}] as PlainDesc)),\n") ++
    "    },\n    checkpoints: new SqliteCheckpointStore(db),\n" else "") ++
  "  };\n}\n"

/-- ADR-0062: reads every stored event, as the layer reads it, and lists the
aggregates whose events cannot be read (TypeScript). -/
def storedEventCheck (k : Nat) : String :=
  (if k == 0 then "" else
    "\n/** How `sqliteStores` decided the event schema of the events stored without one\n(versions 1 and 2 of the stored shape; ADR-0065). */\n" ++
    "export interface LegacyEventSchema {\n  /** The schema they are read in (0: the database has none of them). */\n  readonly schema: number;\n" ++
    "  /** \"recorded\": recorded in the database before; \"declared\": the domain's\n  `legacy_event_schema`; \"inferred\": 1, as the database knew no other schema;\n  \"none\": 0, as the database has no such events. The last three are recorded now. */\n" ++
    "  readonly decided: \"recorded\" | \"declared\" | \"inferred\" | \"none\";\n}\n") ++
  "\n/** What `checkStoredEvents` found (ADR-0062): how many aggregates the event\nstore lists, and those whose events this layer cannot read, each with the first\nreason" ++ (if k == 0 then "" else "; and the schema of the events stored without one, when given\n(ADR-0065)") ++ ". */\n" ++
  "export interface StoredEventCheck {\n  readonly aggregates: number;\n  readonly unreadable: ReadonlyArray<{ readonly aggregateId: string; readonly reason: string }>;\n" ++
  (if k == 0 then "" else "  readonly legacyEventSchema?: LegacyEventSchema;\n") ++ "}\n\n" ++
  "/** Reads every stored event as this layer reads it (versions of the stored\nshape, upcasts of earlier event schemas) and lists the aggregates whose events\ncannot be read (ADR-0062). Writes nothing. Run it before a new version of the\nlayer starts on stored events, and before rebuilding read models: an\naggregate it lists cannot be rebuilt, nor take commands, with this layer.\nNeeds the event store's `changesSince` to find the aggregates (throws\nwithout it)." ++
  (if k == 0 then "" else " Pass `legacy` (`legacyEventSchema` of the SQLite stores) to\nhave the schema of the events stored without one in the result.") ++ " */\n" ++
  (if k == 0 then "export async function checkStoredEvents(store: EventStore<handler.Event>): Promise<StoredEventCheck> {\n"
   else "export async function checkStoredEvents(store: EventStore<handler.Event>, legacy?: LegacyEventSchema): Promise<StoredEventCheck> {\n") ++
  "  if (store.changesSince === undefined) throw new Error(\"the event store does not list its changes (changesSince is missing): checkStoredEvents cannot find the aggregates\");\n" ++
  "  const ids = [...new Set((await store.changesSince(0)).map((change) => change.aggregateId))];\n" ++
  "  const unreadable: Array<{ readonly aggregateId: string; readonly reason: string }> = [];\n" ++
  "  for (const aggregateId of ids) {\n    try {\n      await store.load(aggregateId);\n    } catch (e) {\n      unreadable.push({ aggregateId, reason: e instanceof Error ? e.message : String(e) });\n    }\n  }\n" ++
  (if k == 0 then "  return { aggregates: ids.length, unreadable };\n}\n"
   else "  return { aggregates: ids.length, unreadable, ...(legacy === undefined ? {} : { legacyEventSchema: legacy }) };\n}\n")

def main (m : Model) (info : TSApi.Info) (nm : String → String) (eventCodec : Option (String × String)) : String :=
  let S := pascalStem m.stem
  let hasQ := !m.readModels.isEmpty
  header m "Composition root: the only module that knows every layer." ++
  (if eventCodec.isSome || m.schemas.length > 1 then s!"import * as domain from \"./domain/{m.stem}.js\";\n" else "") ++
  "import type * as handler from \"./application/command_handler.js\";\nimport type { EventStore } from \"./application/ports/event_store.js\";\n" ++
  (if hasQ then "import { Dispatcher } from \"./application/dispatcher.js\";\nimport type { CheckpointStore } from \"./application/ports/checkpoint_store.js\";\n" ++
    "import { Projector, deferred, type ReadModelStores } from \"./application/read_models.js\";\n" else "") ++
  String.join (m.useCases.map fun u => s!"import \{ {capFirst u.name}Interactor } from \"./application/usecases/{snake u.name}.js\";\n") ++
  String.join (m.queries.map fun (_, x) => s!"import \{ {capFirst x.name}Interactor } from \"./application/queries/{snake x.name}.js\";\n") ++
  s!"import \{ {S}Controller } from \"./adapters/controllers/{m.stem}_controller.js\";\n" ++
  "import { InMemoryEventStore } from \"./adapters/gateways/in_memory_event_store.js\";\n" ++
  "import { fromPlain, toPlain, type PlainDesc } from \"./adapters/plain_json.js\";\nimport * as schema from \"./adapters/schema.js\";\n" ++
  "import { checkEventSchemas, createSchema, type Codec, type EventSchemaFingerprint, type SqliteDatabase } from \"./adapters/gateways/sqlite.js\";\n" ++
  "import { SqliteEventStore } from \"./adapters/gateways/sqlite_event_store.js\";\n" ++
  (if hasQ then "import { SqliteCheckpointStore } from \"./adapters/gateways/sqlite_checkpoint_store.js\";\nimport { SqliteReadModelStore } from \"./adapters/gateways/sqlite_read_model_store.js\";\n" else "") ++
  (if hasQ then "import { InMemoryCheckpointStore } from \"./adapters/gateways/in_memory_checkpoint_store.js\";\nimport { InMemoryReadModelStore } from \"./adapters/gateways/in_memory_read_model_store.js\";\n\n" ++
    "/** A fresh in-memory store for every read model. */\nexport function inMemoryReadModels(): ReadModelStores {\n  return {\n" ++
    String.join (m.readModels.map fun r => s!"    {r.name}: new InMemoryReadModelStore(),\n") ++ "  };\n}\n\n" ++
    "/** A dispatcher for these stores: it brings the read models up to date from\nthe event store, apart from the commands (ADR-0055). Call `runOnce` as often\nas you like. */\n" ++
    "export function createDispatcher(\n  store: EventStore<handler.Event>,\n  readModels: ReadModelStores,\n  checkpoints: CheckpointStore = new InMemoryCheckpointStore(),\n): Dispatcher<handler.Event> {\n" ++
    "  return new Dispatcher(store, new Projector(store, readModels), checkpoints);\n}\n\n" ++
    "/** Wires the use cases and queries to the stores (in memory by default; pass\ndatabase adapters in production). With `projection` \"deferred\" a command does\nnot update the read models itself: a dispatcher on the same stores does. */\n" ++
    s!"export function createController(\n  store: EventStore<handler.Event> = new InMemoryEventStore<handler.Event>(),\n  readModels: ReadModelStores = inMemoryReadModels(),\n  projection: \"sync\" | \"deferred\" = \"sync\",\n): {S}Controller \{\n" ++
    "  const projector = projection === \"sync\" ? new Projector(store, readModels) : deferred;\n"
   else "\n/** Wires the use cases to `store` (in memory by default; pass a database adapter in production). */\n" ++
    s!"export function createController(store: EventStore<handler.Event> = new InMemoryEventStore<handler.Event>()): {S}Controller \{\n") ++
  s!"  return new {S}Controller(\{\n" ++
  String.join (m.useCases.map fun u => s!"    {u.name}: (output) => new {capFirst u.name}Interactor(store, {if hasQ then "projector, " else ""}output),\n") ++
  String.join (m.queries.map fun (r, x) => s!"    {x.name}: (output) => new {capFirst x.name}Interactor(readModels.{r.name}, output),\n") ++
  "  });\n}\n" ++ storedEventCheck m.schemas.length ++ sqliteWiring m info nm eventCodec

def plainJson (m : Model) : String :=
  header m "Runtime of the plain JSON conversion (the same for every domain)." ++ (include_str "cleanarch/plain_json.ts")

/-- The conformance kit (ADR-0056): the traces of the runtime model and the
requirements on adapters, run on stores the user supplies. A layer of its own
(`conformance/`): it knows every other layer, nothing knows it. -/
-- The kit's checks include `eventStore.refusals` (ADR-0067).
def conformance (m : Model) : String :=
  let hasQ := !m.readModels.isEmpty
  header m "Conformance kit: checks stores (your adapters) against the runtime model (ADR-0056)." ++
  "import * as app from \"../main.js\";\nimport * as schema from \"../adapters/schema.js\";\n" ++
  "import { fromPlain, toPlain, type PlainDesc } from \"../adapters/plain_json.js\";\n" ++
  "import { InMemoryEventStore } from \"../adapters/gateways/in_memory_event_store.js\";\n" ++
  (if hasQ then "import { InMemoryCheckpointStore } from \"../adapters/gateways/in_memory_checkpoint_store.js\";\n" else "") ++
  "import type * as handler from \"../application/command_handler.js\";\n" ++
  "import type { AppendResult, EventStore, EventStream } from \"../application/ports/event_store.js\";\n" ++
  (if hasQ then "import { Projector, type ReadModelStores } from \"../application/read_models.js\";\n" else "") ++
  "\ntype Event = handler.Event;\n\n" ++
  (if hasQ then "/** One store per read model (the layout's `ReadModelStores`). */\nexport type Stores = ReadModelStores;\n\n"
   else "/** The domain has no read models. */\nexport type Stores = { readonly [name: string]: never };\n\n") ++
  s!"const ENTRY = {q m.entry};\n" ++
  s!"const READ_MODELS: ReadonlyArray<string> = {strs (m.readModels.map (·.name))};\n" ++
  s!"const MODEL_DESCS: \{ readonly [name: string]: PlainDesc } = {if hasQ then "schema.readModels" else "{}"};\n" ++
  "const wiring: Wiring = {\n" ++
  (if hasQ then
    "  controller: (events, models, projection) => app.createController(events, models, projection),\n" ++
    "  projector: (events, models) => new Projector(events, models),\n" ++
    "  dispatcher: (events, models, checkpoints) => app.createDispatcher(events, models, checkpoints),\n" ++
    "  inMemoryModels: () => app.inMemoryReadModels(),\n" ++
    "  inMemoryCheckpoints: () => new InMemoryCheckpointStore(),\n"
   else
    "  controller: (events) => app.createController(events),\n" ++
    "  projector: () => undefined,\n  dispatcher: () => undefined,\n  inMemoryModels: () => undefined,\n  inMemoryCheckpoints: () => undefined,\n") ++
  "};\n" ++ (include_str "cleanarch/adapter_conformance.ts")

def files (m : Model) (info : TSApi.Info) (domainSrc : String) : Except String (List File) := do
  let fn (id : String) : Except String String :=
    match info.fns.find? (·.1 == id) with
    | some (_, s) => pure s
    | none => throw s!"--arch clean: the TypeScript façade has no short name for {id} (reserved or ambiguous name)"
  let decide ← fn m.decideId
  let replay ← fn m.replayId
  let methods := (m.useCases.map (·.name) ++ m.queries.map (·.2.name)).map method
  unless methods.eraseDups.length == methods.length do
    throw "--arch clean: two use cases would get the same controller method name"
  for id in m.readModels.flatMap (fun r => [r.initialId, r.applyId] ++ r.queries.map (·.defId)) do
    let _ ← fn id
  let nm (id : String) : String := ((info.fns.find? (·.1 == id)).map (·.2)).getD ""
  -- ADR-0057: the façade's JSON codec of the event type, when it has one
  let eventCodec : Option (String × String) :=
    ((info.aliases.find? (·.1 == m.event)).bind fun (_, a) => info.codecs.find? (·.1 == a)).map (·.2)
  let querySide : List File := if m.readModels.isEmpty then [] else [
    ⟨"application/ports/read_model_store.ts", readModelStore m⟩,
    ⟨"application/read_models.ts", readModels m info nm⟩] ++
    (m.queries.map fun (r, x) => ⟨s!"application/queries/{snake x.name}.ts", query m info nm r x⟩) ++ [
    ⟨"adapters/gateways/in_memory_read_model_store.ts", inMemoryReadModelStore m⟩,
    ⟨"application/ports/checkpoint_store.ts", checkpointStore m⟩,
    ⟨"application/dispatcher.ts", dispatcher m⟩,
    ⟨"adapters/gateways/in_memory_checkpoint_store.ts", inMemoryCheckpointStore m⟩,
    ⟨"adapters/gateways/sqlite_read_model_store.ts", sqliteReadModelStore m⟩,
    ⟨"adapters/gateways/sqlite_checkpoint_store.ts", sqliteCheckpointStore m⟩]
  return [
    ⟨s!"domain/{m.stem}.ts", domainSrc⟩,
    ⟨"application/ports/event_store.ts", eventStore m⟩,
    ⟨"application/command_handler.ts", commandHandler m info decide replay⟩] ++
    (m.useCases.map fun u => ⟨s!"application/usecases/{snake u.name}.ts", useCase m info u⟩) ++ querySide ++ [
    ⟨"adapters/plain_json.ts", plainJson m⟩,
    ⟨"adapters/schema.ts", schema m⟩,
    ⟨s!"adapters/presenters/{m.stem}_presenter.ts", presenter m⟩,
    ⟨s!"adapters/controllers/{m.stem}_controller.ts", controller m⟩,
    ⟨"adapters/gateways/in_memory_event_store.ts", inMemoryEventStore m⟩,
    ⟨"adapters/gateways/sqlite.ts", sqliteCommon m⟩,
    ⟨"adapters/gateways/sqlite_event_store.ts", sqliteEventStore m⟩,
    ⟨"main.ts", main m info nm eventCodec⟩,
    ⟨"conformance/adapter_conformance.ts", conformance m⟩]

end TS

/-! ## Python -/
namespace Py

def header (m : Model) (what : String) : String :=
  s!"# Generated by domainc (clean architecture, ADR-0047) for {m.entry}. Do not edit.\n# {what}\n" ++
  "# Glue without business rules; not verified (the proofs cover the model).\n"

def future : String := "from __future__ import annotations\n\n"

/-- Module / method name: snake_case, with `_` appended to a Python keyword
or a name the generated code uses itself. -/
def ident (n : String) : String :=
  let s := snake n
  if PythonIR.pyKeywords.contains s || ["dispatch", "handler", "domain", "schema", "models"].contains s then s ++ "_" else s

def strs (xs : List String) : String := PythonIR.pyTuple (xs.map q)

def cls (f : PythonIR.Facade) (t : Ty) : Except String String :=
  match f.aliases.find? (·.1 == t) with
  | some (_, a) => pure ("domain." ++ a)
  | none => throw s!"--arch clean: the Python façade has no class for {(TSApi.tyName t).getD "a type"}"

partial def desc (f : PythonIR.Facade) : Ty → Except String String
  | .nat => pure "(\"nat\",)"
  | .int => pure "(\"int\",)"
  | .bool => pure "(\"bool\",)"
  | .unit => pure "(\"unit\",)"
  | t@(.enum _ cs) => do return s!"(\"enum\", {strs cs}, {← cls f t})"
  | .prod a b => do return s!"(\"prod\", {← desc f a}, {← desc f b})"
  | .sum a b => do return s!"(\"sum\", {← desc f a}, {← desc f b})"
  | .option a => do return s!"(\"option\", {← desc f a}, {if nullable a then "True" else "False"})"
  | .result e a => do return s!"(\"result\", {← desc f e}, {← desc f a})"
  | .list a => do return s!"(\"list\", {← desc f a})"
  | t@(.named _ fs inner) => do
    if t.isVariant then
      let c ← cls f t
      let alts ← (TSApi.variantCtors t).mapM fun (ctor, flds) => recDesc flds (c ++ capFirst ctor)
      return s!"(\"var\", {q (TSApi.tagField t)}, {strs fs}, {PythonIR.pyTuple alts})"
    else match inner.components fs.length with
      | some ts => recDesc (fs.zip ts) (← cls f t)
      | none => desc f inner
where
  recDesc (flds : List (String × Ty)) (c : String) : Except String String := do
    let ds ← flds.mapM fun (_, t) => desc f t
    return s!"(\"rec\", {strs (flds.map (·.1))}, {PythonIR.pyTuple ds}, {c}, {strs (flds.map fun (n, _) => snake n)})"

def ty (f : PythonIR.Facade) (t : Ty) : Except String String :=
  match PythonIR.apiPy f.aliases "domain." t with
  | some s => pure s
  | none => throw s!"--arch clean: the Python façade has no class for a type used by the decider"

def idAttr (m : Model) : String := snake m.idKey

def pkgInit (m : Model) (what : String) : String := header m what

def eventStore (m : Model) : String :=
  header m "Gateway port: where the events of an aggregate live. Implemented in the adapters layer." ++ future ++
  "from dataclasses import dataclass
from typing import Any, Generic, Optional, Protocol, Sequence, TypeVar, Union

E = TypeVar(\"E\")


@dataclass(frozen=True)
class EventStream(Generic[E]):
    \"\"\"The events of one aggregate and the version to expect when appending.
    The version of a stream is the number of its events (read models count
    positions in the same unit).\"\"\"

    events: Sequence[E]
    version: int


@dataclass(frozen=True)
class Appended:
    version: int


@dataclass(frozen=True)
class VersionConflict:
    actual_version: int


@dataclass(frozen=True)
class Change:
    \"\"\"One append, in the order of all appends of the store (ADR-0055).\"\"\"

    sequence: int
    aggregate_id: str


@dataclass(frozen=True)
class SagaChange(Generic[E]):
    \"\"\"ADR-0067: an append recorded with a saga id, and its events. `version`
    is the version of the stream before the append: its events are at versions
    `version + 1`, `version + 2`, ...\"\"\"

    sequence: int
    aggregate_id: str
    saga_id: str
    version: int
    events: Sequence[E]


@dataclass(frozen=True)
class Duplicate:
    \"\"\"The command id is already recorded for the aggregate: nothing was
    appended; `events` are what that command appended then.\"\"\"

    events: Sequence[Any]


@dataclass(frozen=True)
class Refused:
    \"\"\"ADR-0067: the command id is recorded as refused: nothing was appended.\"\"\"


AppendResult = Union[Appended, VersionConflict, Duplicate, Refused]


class EventStore(Protocol[E]):
    def load(self, aggregate_id: str) -> EventStream[E]: ...

    def append(
        self, aggregate_id: str, expected_version: int, events: Sequence[E], command_id: Optional[str] = None
    ) -> AppendResult:
        \"\"\"Appends only if the stream is still at `expected_version` (optimistic
        concurrency). All or nothing: the events of one append become visible
        together or not at all, also when the process stops in the middle (a
        partly written append breaks the invariants proved for the domain, and
        nothing repairs it). With a `command_id`: in the same atomic write, records
        that this command appended these events, and refuses an id already
        recorded for the aggregate (a re-sent command is applied at most once).

        For requests that carry a command id the adapter must also offer
        `find_command(aggregate_id, command_id)`, returning what that command
        appended or None (a use case given a command id refuses to run on a
        store without it). A store used without command ids may omit both.

        For a dispatcher the adapter must offer `changes_since(sequence)`: the
        appends after `sequence` (0: all of them) as `Change`s, in order, with
        increasing sequence numbers.

        ADR-0067: for requests asking to record a refusal (commands a saga
        sends) the adapter must also offer `refuse(aggregate_id,
        expected_version, command_id)`: records that the command was refused,
        only if the stream is still at `expected_version`, in one atomic write
        with that check (`Appended` with the unchanged version when recorded),
        refusing an id already recorded (`Duplicate`, or `Refused`); and
        `is_refused(aggregate_id, command_id)`. An id recorded as refused is
        never applied: `append` with it returns `Refused`.

        ADR-0067: for requests that carry a saga id the adapter's `append` must
        also take `saga_id` (a keyword argument, recorded with the append in the
        same atomic write), and the adapter must offer
        `saga_changes_since(sequence)`: the appends after `sequence` recorded with
        a saga id, as `SagaChange`s, in order (the sequence numbers of
        `changes_since`). A use case given a saga id refuses to run on a store
        without it; a saga reads the store with it.\"\"\"
        ...
"

def checkpointStore (m : Model) : String :=
  header m "Port: where a dispatcher remembers how far it got (ADR-0055). Implemented in the adapters layer." ++ future ++
  "from typing import Protocol


class CheckpointStore(Protocol):
    def load(self, name: str) -> int:
        \"\"\"The sequence number up to which the dispatcher `name` has processed the
        changes of the event store (0: nothing yet).\"\"\"
        ...

    def save(self, name: str, sequence: int) -> None: ...
"

def dispatcher (m : Model) : String :=
  header m "Dispatcher: brings the read models up to date from the event store, apart from the commands (ADR-0055)." ++ future ++
  "from dataclasses import dataclass
from typing import Any, Set

from .ports.checkpoint_store import CheckpointStore
from .read_models import ReadModelUpdater


@dataclass(frozen=True)
class DispatchResult:
    #: Appends listed since the checkpoint.
    changes: int
    #: The checkpoint after this round.
    checkpoint: int
    #: False: an aggregate could not be brought up to date; the checkpoint stays
    #: before its change, and the next round tries again.
    current: bool


class Dispatcher:
    \"\"\"One round reads the appends after the checkpoint and catches up the read
    models of every aggregate they name. It may run at any time, any number of
    times, beside the commands and beside other dispatchers: catching up is
    idempotent and a read model never goes back. The checkpoint moves only past
    changes whose aggregate was caught up; after a crash a round repeats work, it
    does not skip any. Scheduling the rounds is left to the caller.\"\"\"

    def __init__(self, events: Any, read_models: ReadModelUpdater, checkpoints: CheckpointStore, name: str = \"read-models\") -> None:
        self._events = events
        self._read_models = read_models
        self._checkpoints = checkpoints
        self._name = name

    def run_once(self) -> DispatchResult:
        changes_since = getattr(self._events, \"changes_since\", None)
        if changes_since is None:
            raise RuntimeError(\"the event store does not list its changes (changes_since is missing)\")
        start = self._checkpoints.load(self._name)
        changes = list(changes_since(start))
        done: Set[str] = set()
        checkpoint = start
        current = True
        for change in changes:
            if change.aggregate_id not in done:
                try:
                    ok = self._read_models.catch_up(change.aggregate_id)
                except Exception:
                    ok = False
                if not ok:
                    current = False
                    break
                done.add(change.aggregate_id)
            checkpoint = change.sequence
        if checkpoint != start:
            self._checkpoints.save(self._name, checkpoint)
        return DispatchResult(len(changes), checkpoint, current)
"

def inMemoryCheckpointStore (m : Model) : String :=
  header m "Gateway: a checkpoint store in memory (tests, examples). Replace it with a database adapter." ++ future ++
  "from typing import Dict


class InMemoryCheckpointStore:
    def __init__(self) -> None:
        self._checkpoints: Dict[str, int] = {}

    def load(self, name: str) -> int:
        return self._checkpoints.get(name, 0)

    def save(self, name: str, sequence: int) -> None:
        self._checkpoints[name] = sequence
"

def commandHandler (m : Model) (f : PythonIR.Facade) (decide replay : String) : Except String String := do
  let proj := !m.readModels.isEmpty
  return header m "The application rule shared by every command use case." ++ future ++
    "from dataclasses import dataclass\nfrom typing import Optional, Sequence, Union\n\n" ++
    s!"from ..domain import {m.stem} as domain\nfrom .ports.event_store import Duplicate, EventStore, Refused, VersionConflict\n" ++
    (if proj then "from .read_models import ReadModelUpdater\n" else "") ++ "\n" ++
    s!"State = {← ty f m.state}\nCommand = {← ty f m.command}\nEvent = {← ty f m.event}\nDomainError = {← ty f m.error}\n" ++ "

@dataclass(frozen=True)
class Accepted:
    aggregate_id: str
    events: Sequence[Event]
    state: State
    version: int
" ++ (if proj then "    #: False: the events are stored but a read model lags (it catches up on the next update).\n    read_models_current: bool\n" else "") ++ "

@dataclass(frozen=True)
class Rejected:
    aggregate_id: str
    error: DomainError
    #: True: the refusal is recorded with the command id (ADR-0067).
    recorded: bool = False


@dataclass(frozen=True)
class AlreadyRejected:
    \"\"\"The command id was already refused (ADR-0067): nothing was decided now.\"\"\"

    aggregate_id: str


@dataclass(frozen=True)
class Conflict:
    aggregate_id: str
    expected_version: int
    actual_version: int


@dataclass(frozen=True)
class AlreadyApplied:
    \"\"\"The command id was already applied: nothing was appended now; `events`
    are what it appended then.\"\"\"

    aggregate_id: str
    events: Sequence[Event]
" ++ (if proj then "    read_models_current: bool\n" else "") ++ "

#: What a command use case reports to its output port.
CommandOutputData = Union[Accepted, Rejected, Conflict, AlreadyApplied, AlreadyRejected]


def _check_refusals(store: EventStore[Event], command_id: Optional[str]) -> None:
    \"\"\"Recording a refusal (ADR-0067) needs a command id and a store that records refusals.\"\"\"
    if command_id is None:
        raise RuntimeError(\"recording a refusal needs a command id\")
    if getattr(store, \"refuse\", None) is None or getattr(store, \"is_refused\", None) is None:
        raise RuntimeError(\"the event store does not record refusals (refuse or is_refused is missing)\")


def _check_saga(store: EventStore[Event]) -> None:
    \"\"\"Recording a saga id (ADR-0067) needs a store that lists the appends recorded with one.\"\"\"
    if getattr(store, \"saga_changes_since\", None) is None:
        raise RuntimeError(\"the event store does not record saga ids (saga_changes_since is missing)\")

" ++ (if proj then "
def _duplicate(projector: ReadModelUpdater, aggregate_id: str, events: Sequence[Event]) -> CommandOutputData:
    \"\"\"A re-sent command changes nothing; it is a good moment to bring the read
    models up to date (the first attempt may have stopped before doing so).\"\"\"
    try:
        current = projector.catch_up(aggregate_id)
    except Exception:
        current = False
    return AlreadyApplied(aggregate_id, tuple(events), current)


def execute(
    store: EventStore[Event],
    projector: ReadModelUpdater,
    aggregate_id: str,
    command: Command,
    command_id: Optional[str] = None,
    record_refusal: bool = False,
    saga_id: Optional[str] = None,
) -> CommandOutputData:
    \"\"\"Load the history, replay it, let the domain decide, append the new events,
    update the read models. With a `command_id`, a command that was already
    applied is answered as a duplicate and applied at most once.\"\"\"
    if record_refusal:
        _check_refusals(store, command_id)
    if saga_id is not None:
        _check_saga(store)
    if command_id is not None:
        find = getattr(store, \"find_command\", None)
        if find is None:
            # an adapter without command ids would silently apply a re-sent command twice
            raise RuntimeError(\"the event store does not support command ids (find_command is missing)\")
        prior = find(aggregate_id, command_id)
        if prior is not None:
            return _duplicate(projector, aggregate_id, prior)
        is_refused = getattr(store, \"is_refused\", None)
        if is_refused is not None and is_refused(aggregate_id, command_id):
            return AlreadyRejected(aggregate_id)" else "
def execute(
    store: EventStore[Event],
    aggregate_id: str,
    command: Command,
    command_id: Optional[str] = None,
    record_refusal: bool = False,
    saga_id: Optional[str] = None,
) -> CommandOutputData:
    \"\"\"Load the history, replay it, let the domain decide, append the new events.
    With a `command_id`, a command that was already applied is answered as a
    duplicate and applied at most once.\"\"\"
    if record_refusal:
        _check_refusals(store, command_id)
    if saga_id is not None:
        _check_saga(store)
    if command_id is not None:
        find = getattr(store, \"find_command\", None)
        if find is None:
            # an adapter without command ids would silently apply a re-sent command twice
            raise RuntimeError(\"the event store does not support command ids (find_command is missing)\")
        prior = find(aggregate_id, command_id)
        if prior is not None:
            return AlreadyApplied(aggregate_id, tuple(prior))
        is_refused = getattr(store, \"is_refused\", None)
        if is_refused is not None and is_refused(aggregate_id, command_id):
            return AlreadyRejected(aggregate_id)") ++ "
    stream = store.load(aggregate_id)
    history = tuple(stream.events)
" ++ s!"    decision = domain.{decide}(domain.{replay}(history), command)
    if isinstance(decision, domain.Err):
        if not record_refusal or command_id is None:
            return Rejected(aggregate_id, decision.error)
        # ADR-0067: a refusal that is not recorded can be followed by the same command being accepted
        refused = store.refuse(aggregate_id, stream.version, command_id)  # type: ignore[attr-defined]
        if isinstance(refused, Duplicate):
" ++ (if proj then "            return _duplicate(projector, aggregate_id, refused.events)" else "            return AlreadyApplied(aggregate_id, tuple(refused.events))") ++ "
        if isinstance(refused, Refused):
            return AlreadyRejected(aggregate_id)
        if isinstance(refused, VersionConflict):
            return Conflict(aggregate_id, stream.version, refused.actual_version)
        return Rejected(aggregate_id, decision.error, True)
" ++ s!"    events = tuple(decision.value)
    if saga_id is not None:
        appended = store.append(aggregate_id, stream.version, events, command_id, saga_id=saga_id)  # type: ignore[call-arg]
    elif command_id is None:
        appended = store.append(aggregate_id, stream.version, events)
    else:
        appended = store.append(aggregate_id, stream.version, events, command_id)
    if isinstance(appended, Duplicate):
" ++ (if proj then "        return _duplicate(projector, aggregate_id, appended.events)" else "        return AlreadyApplied(aggregate_id, tuple(appended.events))") ++ "
    if isinstance(appended, Refused):
        return AlreadyRejected(aggregate_id)
    if isinstance(appended, VersionConflict):
        return Conflict(aggregate_id, stream.version, appended.actual_version)
" ++ (if proj then "    # The events are stored: a failure to update the read models must not turn the
    # accepted command into an error. The read models catch up on the next update.
    try:
        current = projector.project(aggregate_id, stream.version, events)
    except Exception:
        current = False
" else "") ++ s!"    return Accepted(aggregate_id, events, domain.{replay}(history + events), appended.version{if proj then ", current" else ""})
"

def commandExpr (m : Model) (f : PythonIR.Facade) (u : UseCase) : Except String String := do
  match m.shape, m.command with
  | .variant, t =>
    return s!"{← cls f t}{capFirst u.name}(" ++ ", ".intercalate (u.fields.map fun (n, _) => s!"{snake n}=input_data.{snake n}") ++ ")"
  | .kinded kt, t@(.named _ fs _) =>
    let k ← cls f kt
    return s!"{← cls f t}(" ++ ", ".intercalate (fs.map fun n =>
      if n == "kind" then s!"kind={k}.{PythonIR.upperSnake u.name}" else s!"{snake n}=input_data.{snake n}") ++ ")"
  | .enum, t => return s!"{← cls f t}.{PythonIR.upperSnake u.name}"
  | _, _ => return "input_data.command"

def useCase (m : Model) (f : PythonIR.Facade) (u : UseCase) : Except String String := do
  let P := capFirst u.name
  let fieldLines ← u.fields.mapM fun (n, t) => do return s!"    {snake n}: {← ty f t}\n"
  let seq := fieldLines.any fun l => (l.splitOn "Sequence[").length > 1
  let proj := !m.readModels.isEmpty
  return header m s!"Use case {u.name}: input data, ports and interactor." ++ future ++
    "from dataclasses import dataclass\nfrom typing import Optional, Protocol" ++ (if seq then ", Sequence" else "") ++ "\n\n" ++
    s!"from ...domain import {m.stem} as domain\nfrom .. import command_handler as handler\nfrom ..ports.event_store import EventStore\n" ++
    (if proj then "from ..read_models import ReadModelUpdater\n" else "") ++ "\n\n" ++
    s!"@dataclass(frozen=True)\nclass {P}InputData:\n    {idAttr m}: str\n" ++ String.join fieldLines ++
    s!"    #: Identifies this command, so that sending it again applies it at most once.\n    {snake m.cmdIdKey}: Optional[str] = None\n" ++
    s!"    #: Record a refusal with the command id (ADR-0067: commands a saga sends).\n    {snake m.refusalKey}: bool = False\n" ++
    s!"    #: The saga to tell about the events (ADR-0067): recorded with the append.\n    {snake m.sagaKey}: Optional[str] = None\n\n\n" ++
    s!"{P}OutputData = handler.CommandOutputData\n\n\n" ++
    s!"class {P}InputPort(Protocol):\n    \"\"\"Input port: what the controller calls.\"\"\"\n\n    def handle(self, input_data: {P}InputData) -> None: ...\n\n\n" ++
    s!"class {P}OutputPort(Protocol):\n    \"\"\"Output port: implemented by the presenter.\"\"\"\n\n    def complete(self, output_data: {P}OutputData) -> None: ...\n\n\n" ++
    s!"class {P}Interactor:\n    def __init__(self, store: EventStore[handler.Event], {if proj then "projector: ReadModelUpdater, " else ""}output: {P}OutputPort) -> None:\n" ++
    "        self._store = store\n" ++ (if proj then "        self._projector = projector\n" else "") ++ "        self._output = output\n\n" ++
    s!"    def handle(self, input_data: {P}InputData) -> None:\n        command: handler.Command = {← commandExpr m f u}\n" ++
    s!"        self._output.complete(handler.execute(self._store, {if proj then "self._projector, " else ""}input_data.{idAttr m}, command, input_data.{snake m.cmdIdKey}, input_data.{snake m.refusalKey}, input_data.{snake m.sagaKey}))\n"

/-! ### Query side (ADR-0048) -/

def readModelStore (m : Model) : String :=
  header m "Port: where the read models live. Implemented in the adapters layer." ++ future ++
  "from dataclasses import dataclass
from typing import Generic, Optional, Protocol, TypeVar

M = TypeVar(\"M\")


@dataclass(frozen=True)
class ReadModelSnapshot(Generic[M]):
    \"\"\"A read model of one aggregate and how many of its events it has seen.\"\"\"

    model: M
    position: int


@dataclass(frozen=True)
class StoredReadModel(Generic[M]):
    \"\"\"What a store holds for one aggregate (ADR-0059).\"\"\"

    #: How many times the read model of the aggregate was discarded (0: never).
    generation: int
    #: None: no event of the aggregate has been applied in this generation yet.
    snapshot: Optional[ReadModelSnapshot[M]]


class ReadModelStore(Protocol[M]):
    def load(self, aggregate_id: str) -> StoredReadModel[M]:
        \"\"\"The generation and the snapshot as they are stored at one moment (if
        they are read apart, the generation first).\"\"\"
        ...

    def save(self, aggregate_id: str, expected_generation: int, expected_position: int, snapshot: ReadModelSnapshot[M]) -> bool:
        \"\"\"Stores `snapshot` only if the stored read model is still in
        `expected_generation` and at `expected_position` (0: nothing stored in
        this generation yet), the two as `load` answered them. Returns False,
        storing nothing, otherwise: another writer got in first (an older
        projection never overwrites a newer one), or the read model was
        discarded since it was read (what was read before a rebuild is never
        saved after it). The model and its position are stored together. If a
        save can be torn, or the stored read model is damaged in any other way,
        catching up does not repair it (the position is trusted): rebuild it
        (`Projector.rebuild`: discard it and catch up from the first event).

        To rebuild a read model (ADR-0058) the adapter must also offer
        `discard(aggregate_id)`: it removes the stored read model of the
        aggregate, whatever it is, and starts its next generation (`load` then
        answers the generation it had plus one and no snapshot). The generation
        never goes back, also for an aggregate nothing was stored for.
        `Projector.rebuild` refuses a store without it; a store without it is
        always in generation 0.\"\"\"
        ...
"

def inMemoryReadModelStore (m : Model) : String :=
  header m "Gateway: a read model store in memory (tests, examples). Replace it with a database adapter." ++ future ++
  "from typing import Dict, Generic, TypeVar

from ...application.ports.read_model_store import ReadModelSnapshot, StoredReadModel

M = TypeVar(\"M\")


class InMemoryReadModelStore(Generic[M]):
    def __init__(self) -> None:
        self._snapshots: Dict[str, ReadModelSnapshot[M]] = {}
        self._generations: Dict[str, int] = {}

    def load(self, aggregate_id: str) -> StoredReadModel[M]:
        return StoredReadModel(self._generations.get(aggregate_id, 0), self._snapshots.get(aggregate_id))

    def save(self, aggregate_id: str, expected_generation: int, expected_position: int, snapshot: ReadModelSnapshot[M]) -> bool:
        if self._generations.get(aggregate_id, 0) != expected_generation:
            return False
        current = self._snapshots.get(aggregate_id)
        if (0 if current is None else current.position) != expected_position:
            return False
        self._snapshots[aggregate_id] = snapshot
        return True

    def discard(self, aggregate_id: str) -> None:
        self._snapshots.pop(aggregate_id, None)
        self._generations[aggregate_id] = self._generations.get(aggregate_id, 0) + 1
"

def readModels (m : Model) (f : PythonIR.Facade) (nm : String → String) : Except String String := do
  let aliases ← m.readModels.mapM fun r => do return s!"{capFirst r.name}Model = {← ty f r.ty}\n"
  return header m "Read models: their types, their stores, and the projector that applies events to them." ++ future ++
    "from dataclasses import dataclass\nfrom typing import Any, Callable, List, Optional, Protocol, Sequence, Tuple, TypeVar\n\n" ++
    s!"from ..domain import {m.stem} as domain\nfrom .ports.event_store import EventStore\nfrom .ports.read_model_store import ReadModelSnapshot, ReadModelStore\n\n" ++
    s!"Event = {← ty f m.event}\n" ++ String.join aliases ++ "\nM = TypeVar(\"M\")\n\n\n" ++
    "@dataclass(frozen=True)\nclass ReadModelStores:\n    \"\"\"One store per read model.\"\"\"\n\n" ++
    String.join (m.readModels.map fun r => s!"    {snake r.name}: ReadModelStore[{capFirst r.name}Model]\n") ++ "

def _advance(
    event_store: EventStore[Event],
    store: ReadModelStore[M],
    initial: M,
    step: Callable[[M, Event], M],
    aggregate_id: str,
    from_version: int,
    events: Sequence[Event],
) -> bool:
    \"\"\"One read model, one aggregate: apply `events` (appended when the stream
    was at `from_version`). A read model that is not at that position catches up
    from the event store instead, so a missed update repairs itself. The save is
    conditional on the generation and the position read; when another writer
    got in first, or the read model was discarded in between, the read model is
    read again (a few times). Returns whether it is up to date.\"\"\"
    for attempt in range(3):
        stored = store.load(aggregate_id)
        snapshot = stored.snapshot
        if snapshot is None:
            snapshot = ReadModelSnapshot(initial, 0)
        if attempt == 0 and snapshot.position == from_version:
            pending = tuple(events)
        else:
            pending = tuple(event_store.load(aggregate_id).events)[snapshot.position :]
        if not pending:
            return True
        model = snapshot.model
        for event in pending:
            model = step(model, event)
        if store.save(aggregate_id, stored.generation, snapshot.position, ReadModelSnapshot(model, snapshot.position + len(pending))):
            return True
    return False


class ReadModelUpdater(Protocol):
    \"\"\"What the command side needs of the read models.\"\"\"

    def project(self, aggregate_id: str, from_version: int, events: Sequence[Event]) -> bool: ...

    def catch_up(self, aggregate_id: str) -> bool: ...


class Deferred:
    \"\"\"Leaves the read models to a dispatcher (ADR-0055): the command side does
    not update them, and reports them as not current.\"\"\"

    def project(self, aggregate_id: str, from_version: int, events: Sequence[Event]) -> bool:
        return False

    def catch_up(self, aggregate_id: str) -> bool:
        return False


class Projector:
    \"\"\"Keeps the read models up to date. The command side calls `project` after
    it appended events; a transport that delivers events later can call it too,
    with the version the stream had before the append and the events appended.
    Such notifications may arrive in any order, more than once, or not at all:
    one that does not fit a read model's position is not applied to it (that
    read model catches up from the event store instead), so nothing is applied
    twice or out of order. `project` and `catch_up` return whether every read
    model is up to date.\"\"\"

    def __init__(self, events: EventStore[Event], stores: ReadModelStores) -> None:
        self._events = events
        self._stores = stores

    def project(self, aggregate_id: str, from_version: int, events: Sequence[Event]) -> bool:
        current = True
" ++ String.join (m.readModels.map fun r =>
      s!"        current = _advance(self._events, self._stores.{snake r.name}, domain.{nm r.initialId}, domain.{nm r.applyId}, aggregate_id, from_version, events) and current\n") ++ "        return current

    def catch_up(self, aggregate_id: str) -> bool:
        \"\"\"Brings the read models of the aggregate up to date from the event store
        (after a failure). It trusts the stored position: it does not repair a
        damaged read model.\"\"\"
        return self.project(aggregate_id, -1, ())

    def _discards(self) -> List[Any]:
        \"\"\"The discard of every read model store; raises, before anything is
        discarded, when a store has none.\"\"\"
        stores: Tuple[Any, ...] = (" ++ String.join (m.readModels.map fun r => s!"self._stores.{snake r.name}, ") ++ ")
        discards = [getattr(store, \"discard\", None) for store in stores]
        if any(discard is None for discard in discards):
            raise RuntimeError(\"a read model store cannot discard a read model (discard is missing)\")
        return discards

    def rebuild(self, aggregate_id: str) -> bool:
        \"\"\"Rebuilds the read models of the aggregate (ADR-0058): discards what is
        stored, whatever it is, and catches up from the first event. Afterwards
        the read models are the projection of the whole stream (if nobody else
        wrote in between). Whatever still holds a snapshot read before the
        rebuild cannot save it: discarding starts a new generation (ADR-0059).
        Returns whether every read model is up to date.

        The events are read before anything is discarded: when they cannot be
        read (the event store raises, for instance on a stored event this
        layer's event type cannot read), the read models are left as they
        were and the error is raised.\"\"\"
        discards = self._discards()
        self._events.load(aggregate_id)
        for discard in discards:
            discard(aggregate_id)
        return self.catch_up(aggregate_id)

    def rebuild_all(self) -> Tuple[int, bool]:
        \"\"\"Rebuilds the read models of every aggregate the event store lists.
        Returns how many aggregates, and whether all their read models are up
        to date. An aggregate whose rebuild raises does not stop the others:
        its read models are left as they were (see `rebuild`), and once every
        aggregate has been tried a RuntimeError naming the aggregates that
        failed is raised (from the first error).\"\"\"
        changes_since = getattr(self._events, \"changes_since\", None)
        if changes_since is None:
            raise RuntimeError(\"the event store does not list its changes (changes_since is missing)\")
        self._discards()
        ids = list(dict.fromkeys(change.aggregate_id for change in changes_since(0)))
        current = True
        failed: List[str] = []
        first: Optional[Exception] = None
        for aggregate_id in ids:
            try:
                current = self.rebuild(aggregate_id) and current
            except Exception as error:
                if first is None:
                    first = error
                failed.append(aggregate_id)
        if failed:
            raise RuntimeError(
                \"could not rebuild the read models of %d of %d aggregates (left as they were): %s; the first error: %s\"
                % (len(failed), len(ids), \", \".join(failed), first)
            ) from first
        return (len(ids), current)
"

def query (m : Model) (f : PythonIR.Facade) (nm : String → String) (r : ReadModel) (x : Query) : Except String String := do
  let P := capFirst x.name
  let fieldLines ← x.fields.mapM fun (n, t) => do return s!"    {snake n}: {← ty f t}\n"
  let res ← ty f x.result
  let seq := (fieldLines ++ [res]).any fun l => (l.splitOn "Sequence[").length > 1
  let args := String.join (x.fields.map fun (n, _) => s!", input_data.{snake n}")
  return header m s!"Query {x.name} on the read model {r.name}: input data, ports and interactor." ++ future ++
    "from dataclasses import dataclass\nfrom typing import Protocol" ++ (if seq then ", Sequence" else "") ++ "\n\n" ++
    s!"from ...domain import {m.stem} as domain\nfrom .. import read_models as models\nfrom ..ports.read_model_store import ReadModelStore\n\n\n" ++
    s!"@dataclass(frozen=True)\nclass {P}InputData:\n    {idAttr m}: str\n" ++ String.join fieldLines ++ "\n\n" ++
    s!"@dataclass(frozen=True)\nclass {P}OutputData:\n    aggregate_id: str\n    #: How many events of the aggregate the read model had seen.\n    position: int\n    result: {res}\n\n\n" ++
    s!"class {P}InputPort(Protocol):\n    \"\"\"Input port: what the controller calls.\"\"\"\n\n    def handle(self, input_data: {P}InputData) -> None: ...\n\n\n" ++
    s!"class {P}OutputPort(Protocol):\n    \"\"\"Output port: implemented by the presenter.\"\"\"\n\n    def complete(self, output_data: {P}OutputData) -> None: ...\n\n\n" ++
    s!"class {P}Interactor:\n    def __init__(self, store: ReadModelStore[models.{capFirst r.name}Model], output: {P}OutputPort) -> None:\n" ++
    "        self._store = store\n        self._output = output\n\n" ++
    s!"    def handle(self, input_data: {P}InputData) -> None:\n        snapshot = self._store.load(input_data.{idAttr m}).snapshot\n" ++
    s!"        model: models.{capFirst r.name}Model = domain.{nm r.initialId} if snapshot is None else snapshot.model\n" ++
    "        position = 0 if snapshot is None else snapshot.position\n" ++
    s!"        result = domain.{nm x.defId}(model{args})\n" ++
    s!"        self._output.complete({P}OutputData(input_data.{idAttr m}, position, result))\n"

def schema (m : Model) (f : PythonIR.Facade) : Except String String := do
  let inputs ← m.useCases.mapM fun u => do
    let ds ← u.fields.mapM fun (_, t) => desc f t
    return s!"\n#: Input fields of use case {u.name} (the request also carries {q m.idKey}).\n{PythonIR.upperSnake u.name}_INPUT: Any = (\"rec\", {strs (u.fields.map (·.1))}, {PythonIR.pyTuple ds}, " ++
      s!"{ident u.name}.{capFirst u.name}InputData, {strs (u.fields.map fun (n, _) => snake n)})\n"
  let qinputs ← m.queries.mapM fun (_, x) => do
    let ds ← x.fields.mapM fun (_, t) => desc f t
    return s!"\n#: Input fields and result of query {x.name}.\n{PythonIR.upperSnake x.name}_INPUT: Any = (\"rec\", {strs (x.fields.map (·.1))}, {PythonIR.pyTuple ds}, " ++
      s!"{ident x.name}.{capFirst x.name}InputData, {strs (x.fields.map fun (n, _) => snake n)})\n{PythonIR.upperSnake x.name}_RESULT: Any = {← desc f x.result}\n"
  let inputs := inputs ++ qinputs
  let rmDescs ← m.readModels.mapM fun r => do return s!"    {q r.name}: {← desc f r.ty},\n"
  let schemaDs ← m.schemas.mapM fun t => do return s!"    {← desc f t},\n"
  let schemaDescs := if m.schemas.isEmpty then "" else
    "\n#: The event schema versions (`event_schemas`) up to this layer's event type, the\n#: last one (ADR-0062): stored events of an earlier version are read with its\n#: shape and upcast.\nEVENT_SCHEMAS: Any = (\n" ++ String.join schemaDs ++ ")\n"
  return header m "Plain JSON shapes of the requests and of the view model's parts." ++ future ++ "from typing import Any\n\n" ++
    (if m.queries.isEmpty then "" else s!"from ..application.queries import {", ".intercalate (m.queries.map (ident ·.2.name))}\n") ++
    s!"from ..application.usecases import {", ".intercalate (m.useCases.map (ident ·.name))}\nfrom ..domain import {m.stem} as domain\n\n" ++
    s!"#: The request field holding the aggregate id.\nID_FIELD = {q m.idKey}\n\n" ++
    s!"#: The optional request field of a command holding its command id.\nCOMMAND_ID_FIELD = {q m.cmdIdKey}\n\n" ++
    s!"#: The optional request field of a command asking to record a refusal (ADR-0067).\nREFUSAL_FIELD = {q m.refusalKey}\n\n" ++
    s!"#: The optional request field of a command holding the saga id recorded with its events (ADR-0067).\nSAGA_FIELD = {q m.sagaKey}\n\n" ++
    s!"STATE: Any = {← desc f m.state}\n\nEVENT: Any = {← desc f m.event}\n\nERROR: Any = {← desc f m.error}\n" ++ schemaDescs ++ String.join inputs ++
    (if m.readModels.isEmpty then "" else "\n#: The read models themselves (to show or compare them; queries have their own results).\nREAD_MODELS: Any = {\n" ++
      String.join rmDescs ++ "}\n")

def presenter (m : Model) : String :=
  let S := pascalStem m.stem
  header m "Presenter: the output port of every use case; output data -> view model (plain JSON)." ++ future ++
  "from typing import Any, Dict, Optional

from ...application import command_handler as handler
from .. import schema
from ..plain_json import to_plain

#: status \"accepted\" | \"rejected\" | \"conflict\" | \"duplicate\" | \"duplicateRejected\" | \"invalid\" (\"ok\" for a query) and its fields; json.dumps gives the text.
ViewModel = Dict[str, Any]


" ++ s!"class {S}Presenter:" ++ "
    \"\"\"One presenter per request: it holds the view model of that request.\"\"\"

    def __init__(self) -> None:
        self._view_model: Optional[ViewModel] = None

    def complete(self, output_data: handler.CommandOutputData) -> None:
        if isinstance(output_data, handler.Accepted):
            self._view_model = {
                \"status\": \"accepted\",
                \"aggregateId\": output_data.aggregate_id,
                \"version\": output_data.version,
                \"events\": [to_plain(schema.EVENT, e) for e in output_data.events],
                \"state\": to_plain(schema.STATE, output_data.state),
            }" ++ (if m.readModels.isEmpty then "" else "
            self._view_model[\"readModelsCurrent\"] = output_data.read_models_current") ++ "
        elif isinstance(output_data, handler.Rejected):
            self._view_model = {
                \"status\": \"rejected\",
                \"aggregateId\": output_data.aggregate_id,
                \"error\": to_plain(schema.ERROR, output_data.error),
            }
            if output_data.recorded:
                self._view_model[\"recorded\"] = True
        elif isinstance(output_data, handler.AlreadyRejected):
            self._view_model = {\"status\": \"duplicateRejected\", \"aggregateId\": output_data.aggregate_id}
        elif isinstance(output_data, handler.AlreadyApplied):
            self._view_model = {
                \"status\": \"duplicate\",
                \"aggregateId\": output_data.aggregate_id,
                \"events\": [to_plain(schema.EVENT, e) for e in output_data.events],
            }" ++ (if m.readModels.isEmpty then "" else "
            self._view_model[\"readModelsCurrent\"] = output_data.read_models_current") ++ "
        else:
            self._view_model = {
                \"status\": \"conflict\",
                \"aggregateId\": output_data.aggregate_id,
                \"expectedVersion\": output_data.expected_version,
                \"actualVersion\": output_data.actual_version,
            }

    def view_model(self) -> ViewModel:
        if self._view_model is None:
            raise RuntimeError(\"no output was presented\")
        return self._view_model
" ++ (if m.readModels.isEmpty then "" else s!"

class {S}QueryPresenter:" ++ "
    \"\"\"Presenter of a query (one per request): the result -> view model.\"\"\"

    def __init__(self, desc: Any) -> None:
        self._desc = desc
        self._view_model: Optional[ViewModel] = None

    def complete(self, output_data: Any) -> None:
        self._view_model = {
            \"status\": \"ok\",
            \"aggregateId\": output_data.aggregate_id,
            \"position\": output_data.position,
            \"result\": to_plain(self._desc, output_data.result),
        }

    def view_model(self) -> ViewModel:
        if self._view_model is None:
            raise RuntimeError(\"no output was presented\")
        return self._view_model
")

def controller (m : Model) : String :=
  let S := pascalStem m.stem
  let imports := m.useCases.map fun u =>
    s!"from ...application.usecases.{ident u.name} import {capFirst u.name}InputPort, {capFirst u.name}OutputPort\n"
  let factories := m.useCases.map fun u =>
    s!"    {ident u.name}: Callable[[{capFirst u.name}OutputPort], {capFirst u.name}InputPort]\n"
  let methods := m.useCases.map fun u =>
    let keys := ", ".intercalate ((m.idKey :: u.fields.map (·.1)).map q)
    s!"    def {ident u.name}(self, request: Any) -> ViewModel:\n        \"\"\"Use case {u.name}. `request` is parsed JSON with the keys {keys.replace "\"" "'"}.\"\"\"\n" ++
    s!"        return _run(schema.{PythonIR.upperSnake u.name}_INPUT, request, self._use_cases.{ident u.name})\n\n"
  let qs := m.queries.map (·.2)
  let hasQ := !m.readModels.isEmpty
  let imports := (qs.map fun x =>
    s!"from ...application.queries.{ident x.name} import {capFirst x.name}InputPort, {capFirst x.name}OutputPort\n") ++ imports
  let factories := factories ++ qs.map fun x =>
    s!"    {ident x.name}: Callable[[{capFirst x.name}OutputPort], {capFirst x.name}InputPort]\n"
  let methods := methods ++ m.queries.map fun (r, x) =>
    let keys := ", ".intercalate ((m.idKey :: x.fields.map (·.1)).map fun k => "'" ++ k ++ "'")
    s!"    def {ident x.name}(self, request: Any) -> ViewModel:\n        \"\"\"Query {x.name} on the read model {r.name}. `request` is parsed JSON with the keys {keys}.\"\"\"\n" ++
    s!"        return _run_query(schema.{PythonIR.upperSnake x.name}_INPUT, schema.{PythonIR.upperSnake x.name}_RESULT, request, self._use_cases.{ident x.name})\n\n"
  let routes := (m.useCases.map (·.name) ++ qs.map (·.name)).map fun n => s!"            {q n}: self.{ident n},\n"
  header m "Controller: plain JSON request -> input data -> input port; returns the presenter's view model." ++ future ++
  "from dataclasses import dataclass\nfrom typing import Any, Callable, Tuple\n\n" ++ String.join imports ++
  s!"from .. import schema\nfrom ..plain_json import PlainJsonError, parse_request\nfrom ..presenters.{m.stem}_presenter import {S}Presenter, {if hasQ then S ++ "QueryPresenter, " else ""}ViewModel\n\n" ++
  s!"USE_CASE_NAMES: Tuple[str, ...] = {strs (m.useCases.map (·.name))}\n" ++
  (if hasQ then s!"QUERY_NAMES: Tuple[str, ...] = {strs (qs.map (·.name))}\n" else "") ++ "\n\n" ++
  "@dataclass(frozen=True)\nclass UseCases:\n    \"\"\"How the controller gets a use case wired to the presenter of one request.\"\"\"\n\n" ++
  String.join factories ++ "\n\n" ++
  "def _run(desc: Any, request: Any, make: Callable[[Any], Any]) -> ViewModel:\n    try:\n        input_data = parse_request(schema.ID_FIELD, desc, request, schema.COMMAND_ID_FIELD, schema.REFUSAL_FIELD, schema.SAGA_FIELD)\n" ++
  "    except PlainJsonError as ex:\n        return {\"status\": \"invalid\", \"message\": str(ex)}\n" ++
  s!"    presenter = {S}Presenter()\n    make(presenter).handle(input_data)\n    return presenter.view_model()\n\n\n" ++
  (if hasQ then "def _run_query(desc: Any, result: Any, request: Any, make: Callable[[Any], Any]) -> ViewModel:\n    try:\n        input_data = parse_request(schema.ID_FIELD, desc, request)\n" ++
    "    except PlainJsonError as ex:\n        return {\"status\": \"invalid\", \"message\": str(ex)}\n" ++
    s!"    presenter = {S}QueryPresenter(result)\n    make(presenter).handle(input_data)\n    return presenter.view_model()\n\n\n" else "") ++
  s!"class {S}Controller:\n    def __init__(self, use_cases: UseCases) -> None:\n        self._use_cases = use_cases\n\n" ++
  String.join methods ++
  "    def dispatch(self, use_case: str, request: Any) -> ViewModel:\n        \"\"\"Routes by use case or query name (for a transport that carries the name as data).\"\"\"\n" ++
  "        routes = {\n" ++ String.join routes ++ "        }\n        method = routes.get(use_case)\n        if method is None:\n" ++
  "            return {\"status\": \"invalid\", \"message\": \"unknown use case: \" + use_case}\n        return method(request)\n"

def inMemoryEventStore (m : Model) : String :=
  header m "Gateway: an event store in memory (tests, examples). Replace it with a database adapter." ++ future ++
  "from typing import Dict, Generic, List, Optional, Sequence, Set, Tuple, TypeVar

from ...application.ports.event_store import Appended, AppendResult, Change, Duplicate, EventStream, Refused, SagaChange, VersionConflict

E = TypeVar(\"E\")


class InMemoryEventStore(Generic[E]):
    def __init__(self) -> None:
        self._streams: Dict[str, Tuple[E, ...]] = {}
        #: (aggregate id, command id) -> the events that command appended
        self._commands: Dict[Tuple[str, str], Tuple[E, ...]] = {}
        #: (aggregate id, command id) recorded as refused (ADR-0067)
        self._refusals: Set[Tuple[str, str]] = set()
        #: the aggregate of every append, in order (its sequence number is its place, from 1)
        self._log: List[str] = []
        #: the appends recorded with a saga id (ADR-0067), in order
        self._saga_log: List[SagaChange[E]] = []

    def load(self, aggregate_id: str) -> EventStream[E]:
        events = self._streams.get(aggregate_id, ())
        return EventStream(events, len(events))

    def append(
        self, aggregate_id: str, expected_version: int, events: Sequence[E], command_id: Optional[str] = None, saga_id: Optional[str] = None
    ) -> AppendResult:
        if command_id is not None and (aggregate_id, command_id) in self._commands:
            return Duplicate(self._commands[(aggregate_id, command_id)])
        if command_id is not None and (aggregate_id, command_id) in self._refusals:
            return Refused()
        current = self._streams.get(aggregate_id, ())
        if len(current) != expected_version:
            return VersionConflict(len(current))
        updated = current + tuple(events)
        self._streams[aggregate_id] = updated
        self._log.append(aggregate_id)
        if saga_id is not None:
            self._saga_log.append(SagaChange(len(self._log), aggregate_id, saga_id, expected_version, tuple(events)))
        if command_id is not None:
            self._commands[(aggregate_id, command_id)] = tuple(events)
        return Appended(len(updated))

    def find_command(self, aggregate_id: str, command_id: str) -> Optional[Tuple[E, ...]]:
        return self._commands.get((aggregate_id, command_id))

    def refuse(self, aggregate_id: str, expected_version: int, command_id: str) -> AppendResult:
        if (aggregate_id, command_id) in self._commands:
            return Duplicate(self._commands[(aggregate_id, command_id)])
        if (aggregate_id, command_id) in self._refusals:
            return Refused()
        current = self._streams.get(aggregate_id, ())
        if len(current) != expected_version:
            return VersionConflict(len(current))
        self._refusals.add((aggregate_id, command_id))
        return Appended(len(current))

    def is_refused(self, aggregate_id: str, command_id: str) -> bool:
        return (aggregate_id, command_id) in self._refusals

    def changes_since(self, sequence: int) -> List[Change]:
        start = max(0, sequence)
        return [Change(start + i + 1, aggregate_id) for i, aggregate_id in enumerate(self._log[start:])]

    def saga_changes_since(self, sequence: int) -> List[SagaChange[E]]:
        return [change for change in self._saga_log if change.sequence > sequence]
"

/-! ### SQLite gateways (ADR-0057): the same for every domain -/

def sqliteCommon (m : Model) : String :=
  header m "Gateways over SQLite: the connection they need, the tables, transactions (ADR-0057)." ++ future ++ (include_str "cleanarch/sqlite.py")

def sqliteEventStore (m : Model) : String :=
  header m "Gateway: an event store over SQLite (ADR-0057)." ++ future ++ (include_str "cleanarch/sqlite_event_store.py")

def sqliteReadModelStore (m : Model) : String :=
  header m "Gateway: a read model store over SQLite (ADR-0057)." ++ future ++ (include_str "cleanarch/sqlite_read_model_store.py")

def sqliteCheckpointStore (m : Model) : String :=
  header m "Gateway: a checkpoint store over SQLite (ADR-0057)." ++ future ++ (include_str "cleanarch/sqlite_checkpoint_store.py")

/-- The part of `main` that wires the SQLite gateways; see `TS.sqliteWiring`
for what is stored in which format (ADR-0062: events with the version of
their stored shape). -/
def sqliteWiring (m : Model) (f : PythonIR.Facade) (nm : String → String) (eventCodec : Option (String × String)) : String :=
  let hasQ := !m.readModels.isEmpty
  let (enc, dec) := ("encode_stored_event", "decode_stored_event")
  let k := m.schemas.length
  let v1doc := match eventCodec with
    | some _ => "A value without a version is version 1,\n    as layers before ADR-0062 stored it: the value format of the fixtures (the\n    domain module's codec), where a constructor is stored by its position only.\n"
    | none => "A value without a version is version 1,\n    as layers before ADR-0062 stored it: the plain JSON of `adapters/schema`.\n"
  let readV1 := match eventCodec with
    | some (_, d) => s!"    return domain.{d}(stored)\n"
    | none => "    old: handler.Event = from_plain(schema.EVENT, stored)\n    return old\n"
  let unknown := "        raise ValueError(\"a stored event has a version or shape this layer does not know: \" + json.dumps(stored)[:200])\n"
  -- ADR-0065: the codec of each event schema's type (version 1 of the stored shape)
  let schemaCodecs : List (Option (String × String)) := m.schemas.map fun t =>
    ((f.aliases.find? (·.1 == t)).bind fun (_, a) => f.codecs.find? (·.1 == a)).map (·.2)
  let schemaDesc : String := if k == 1 then "schema.EVENT" else "schema.EVENT_SCHEMAS[n - 1]"
  let codec :=
    if k == 0 then
      "\n\nSTORED_EVENT_VERSION = 2\n\"\"\"The version of the stored shape of events written now (ADR-0062).\"\"\"\n\n\n" ++
      "def encode_stored_event(event: handler.Event) -> Any:\n" ++
      "    \"\"\"Events are stored with the version of their stored shape (ADR-0062).\n" ++
      "    Version 2 (written now): {\"v\": 2, \"event\": ...}, the event as the plain JSON\n    of `adapters/schema`: constructors and fields by name. Use it (and\n    `decode_stored_event`) in your own event store adapter too, so that a changed\n    event type does not read your events as other ones.\"\"\"\n" ++
      "    return {\"v\": STORED_EVENT_VERSION, \"event\": to_plain(schema.EVENT, event)}\n\n\n" ++
      "def decode_stored_event(stored: Any) -> handler.Event:\n" ++
      "    \"\"\"A stored event (see `encode_stored_event`). " ++ v1doc ++
      "    A version this layer does not know is refused (version 3 is written by\n    layers of domains that declare their event schemas).\"\"\"\n" ++
      "    if type(stored) is dict and type(stored.get(\"v\")) is int:\n" ++
      "        if stored[\"v\"] != STORED_EVENT_VERSION or len(stored) != 2 or \"event\" not in stored:\n    " ++ unknown ++
      "        event: handler.Event = from_plain(schema.EVENT, stored[\"event\"])\n        return event\n" ++ readV1
    else
      let steps := String.join ((List.range (k - 1)).map fun i =>
        s!"    if version <= {i + 1}:\n        value = domain.{nm m.upcastIds[i]!}(value)\n")
      let readV1Schema := match eventCodec with
        | some _ =>
          String.join (schemaCodecs.zipIdx.map fun (c, i) => match c with
            | some (_, d) => s!"    if n == {i + 1}:\n        return domain.{d}(stored)\n"
            | none => "") ++
          "    raise ValueError(\"a stored event of version 1 cannot be read in event schema %d: this layer has no codec of its type\" % n)\n"
        | none => s!"    return from_plain({schemaDesc}, stored)\n"
      "\n\nSTORED_EVENT_VERSION = 3\n\"\"\"The version of the stored shape of events written now (ADR-0062).\"\"\"\n\n" ++
      s!"EVENT_SCHEMA = {k}\n\"\"\"The position of this layer's event type in the event schemas (`event_schemas`,\nfrom 1): the schema of the events written now.\"\"\"\n\n" ++
      "LEGACY_EVENT_SCHEMA: Optional[int] = " ++ (match m.legacySchema with | some n => toString n | none => "None") ++ "\n\"\"\"The event schema the domain declares for the events stored without one\n(`legacy_event_schema`; ADR-0065); None: none declared.\"\"\"\n\n\n" ++
      "def encode_stored_event(event: handler.Event) -> Any:\n" ++
      "    \"\"\"Events are stored with the version of their stored shape (ADR-0062).\n" ++
      "    Version 3 (written now): {\"v\": 3, \"schema\": EVENT_SCHEMA, \"event\": ...}, the\n    event as the plain JSON of `adapters/schema` (constructors and fields by\n    name) and the event schema it was written in. Use it (and\n    `decode_stored_event`) in your own event store adapter too, so that a changed\n    event type does not read your events as other ones.\"\"\"\n" ++
      "    return {\"v\": STORED_EVENT_VERSION, \"schema\": EVENT_SCHEMA, \"event\": to_plain(schema.EVENT, event)}\n\n\n" ++
      "def _read_unmarked(stored: Any, n: int) -> Any:\n" ++
      "    \"\"\"A stored event without an event schema (version 2, or version 1), read in\n    event schema `n` (1 to `EVENT_SCHEMA`; ADR-0065).\"\"\"\n" ++
      "    if type(stored) is dict and type(stored.get(\"v\")) is int:\n" ++
      "        if stored[\"v\"] == 2 and len(stored) == 2 and \"event\" in stored:\n" ++
      s!"            return from_plain({schemaDesc}, stored[\"event\"])\n" ++ unknown ++ readV1Schema ++ "\n\n" ++
      "def _fits_unmarked(stored: Any, n: int) -> bool:\n" ++
      "    \"\"\"Whether a value stored without an event schema can be read in event schema\n    `n` (ADR-0065: the schemas named when the database is refused).\"\"\"\n" ++
      "    try:\n        _read_unmarked(stored, n)\n    except Exception:\n        return False\n    return True\n\n\n" ++
      "def decode_stored_event(stored: Any, legacy: int = EVENT_SCHEMA if LEGACY_EVENT_SCHEMA is None else LEGACY_EVENT_SCHEMA) -> handler.Event:\n" ++
      "    \"\"\"A stored event (see `encode_stored_event`). An event of an earlier schema is\n    read with that schema's shape and upcast to this layer's (the upcasts of the\n    spec, whose compatibility is proved there); a later schema is refused.\n    Version 2 ({\"v\": 2, \"event\": ...}, layers that did not know the event\n    schemas), and version 1, carry no event schema: they are read in event\n    schema `legacy` and upcast (ADR-0065; 0: the database has no such events,\n    and one is refused). `legacy` is the schema of the events stored without one\n    (the generated SQLite stores record it in the database when they open it;\n    see `check_event_schemas`); by default the one declared\n    (`LEGACY_EVENT_SCHEMA`), else this layer's. " ++ v1doc ++
      "    A version this layer does not know is refused.\"\"\"\n" ++
      "    if type(stored) is dict and type(stored.get(\"v\")) is int:\n" ++
      "        n = stored.get(\"schema\")\n" ++
      "        if stored[\"v\"] == STORED_EVENT_VERSION and len(stored) == 3 and \"event\" in stored and type(n) is int and 1 <= n <= EVENT_SCHEMA:\n" ++
      (if k == 1 then "            same: handler.Event = from_plain(schema.EVENT, stored[\"event\"])\n            return same\n"
       else "            return _upcast_stored_event(n, from_plain(schema.EVENT_SCHEMAS[n - 1], stored[\"event\"]))\n") ++
      "        if stored[\"v\"] != 2:\n    " ++ unknown ++
      "    if legacy == 0:\n        raise ValueError(\"a stored event has no event schema, and the database records that it has no such events (ADR-0065): it was written after a layer that declares the event schemas used the database\")\n" ++
      (if k == 1 then "    unmarked: handler.Event = _read_unmarked(stored, legacy)\n    return unmarked\n"
       else "    return _upcast_stored_event(legacy, _read_unmarked(stored, legacy))\n") ++

      (if k == 1 then "" else
        "\n\ndef _upcast_stored_event(version: int, value: Any) -> handler.Event:\n" ++
        "    \"\"\"An event of schema `version` upcast to this layer's (ADR-0062).\"\"\"\n" ++ steps ++
        "    upcast: handler.Event = value\n    return upcast\n")
  codec ++
  "\n\nEVENT_SCHEMA_FINGERPRINTS: Tuple[EventSchemaFingerprint, ...] = (" ++
  (if m.schemas.isEmpty then ")\n" else "\n" ++ String.join ((m.schemaNames.zip m.schemaFingerprints).zipIdx.map fun ((n, h), i) =>
    s!"    EventSchemaFingerprint({i + 1}, {q n}, {q h}),\n") ++ ")\n") ++
  "\"\"\"The event schema versions this layer knows (ADR-0062): versions 1 to\n`EVENT_SCHEMA` of the domain's `event_schemas`, with their fingerprints (the\nSHA-256 of the JSON of each IR type, as in `domainc-manifest.json`). Empty: the\ndomain declares no event schemas. `sqlite_stores` records them in the database\nand refuses a database recorded with others (`check_event_schemas`).\"\"\"\n" ++
  "\n\n@dataclass(frozen=True)\nclass SqliteStores:\n    events: SqliteEventStore[handler.Event]\n" ++
  (if hasQ then "    read_models: ReadModelStores\n    checkpoints: SqliteCheckpointStore\n" else "") ++
  (if k == 0 then "" else "    legacy_event_schema: LegacyEventSchema\n    \"\"\"The event schema of the events stored without one, and how it was decided\n    (ADR-0065; see `check_stored_events`).\"\"\"\n") ++
  "\n\ndef sqlite_stores(connection: Connection) -> SqliteStores:\n" ++
  "    \"\"\"The stores over a SQLite database (ADR-0057): pass them to `create_controller`" ++ (if hasQ then "\n    and `create_dispatcher`" else "") ++ ". Creates the tables that do not exist yet, and\n    checks the event schemas recorded in the database (`EVENT_SCHEMA_FINGERPRINTS`;\n    raises ValueError when they are not this layer's). Open\n    `connection` with `adapters.gateways.sqlite.connect`. Events are stored\n    with the version of their stored shape (ADR-0062; see `encode_stored_event`)" ++ (if hasQ then ";\n    read models as the plain JSON of `adapters/schema`" else "") ++ ".\"\"\"\n" ++
  "    create_schema(connection)\n" ++
  (if k == 0 then "    check_event_schemas(connection, EVENT_SCHEMA_FINGERPRINTS)\n    return SqliteStores(\n        events=SqliteEventStore(connection, " ++ enc ++ ", " ++ dec ++ "),\n"
   else "    decided: List[str] = [\"recorded\"]\n" ++
     "    legacy = check_event_schemas(connection, EVENT_SCHEMA_FINGERPRINTS, _fits_unmarked, LEGACY_EVENT_SCHEMA, lambda how: decided.__setitem__(0, how))\n    assert legacy is not None\n    return SqliteStores(\n" ++
     "        events=SqliteEventStore(connection, " ++ enc ++ ", lambda stored: " ++ dec ++ "(stored, legacy)),\n") ++
  (if hasQ then "        read_models=ReadModelStores(\n" ++
    String.join (m.readModels.map fun r => s!"            {snake r.name}=SqliteReadModelStore(\n                connection,\n                {q r.name},\n                lambda model: to_plain(schema.READ_MODELS[{q r.name}], model),\n                lambda stored: from_plain(schema.READ_MODELS[{q r.name}], stored),\n            ),\n") ++
    "        ),\n        checkpoints=SqliteCheckpointStore(connection),\n" else "") ++
  (if k == 0 then "" else "        legacy_event_schema=LegacyEventSchema(legacy, decided[0]),\n") ++
  "    )\n"

/-- ADR-0062: reads every stored event, as the layer reads it, and lists the
aggregates whose events cannot be read (Python). -/
def storedEventCheck (k : Nat) : String :=
  (if k == 0 then "" else
    "\n\n@dataclass(frozen=True)\nclass LegacyEventSchema:\n    \"\"\"How `sqlite_stores` decided the event schema of the events stored without one\n    (versions 1 and 2 of the stored shape; ADR-0065).\"\"\"\n\n" ++
    "    schema: int\n    \"\"\"The schema they are read in (0: the database has none of them).\"\"\"\n" ++
    "    decided: str\n    \"\"\"\"recorded\": recorded in the database before; \"declared\": the domain's\n    `legacy_event_schema`; \"inferred\": 1, as the database knew no other schema;\n    \"none\": 0, as the database has no such events. The last three are recorded now.\"\"\"\n") ++
  "\n\n@dataclass(frozen=True)\nclass UnreadableAggregate:\n    \"\"\"An aggregate whose stored events this layer cannot read, and the first reason.\"\"\"\n\n    aggregate_id: str\n    reason: str\n\n\n" ++
  "@dataclass(frozen=True)\nclass StoredEventCheck:\n    \"\"\"What `check_stored_events` found (ADR-0062)" ++ (if k == 0 then "" else "; and the schema of the events stored\n    without one, when given (ADR-0065)") ++ ".\"\"\"\n\n    aggregates: int\n    unreadable: Tuple[UnreadableAggregate, ...]\n" ++
  (if k == 0 then "" else "    legacy_event_schema: Optional[LegacyEventSchema] = None\n") ++ "\n\n" ++
  (if k == 0 then "def check_stored_events(store: EventStore[handler.Event]) -> StoredEventCheck:\n"
   else "def check_stored_events(store: EventStore[handler.Event], legacy: Optional[LegacyEventSchema] = None) -> StoredEventCheck:\n") ++
  "    \"\"\"Reads every stored event as this layer reads it (versions of the stored\n    shape, upcasts of earlier event schemas) and lists the aggregates whose events\n    cannot be read (ADR-0062). Writes nothing. Run it before a new version of the\n    layer starts on stored events, and before rebuilding read models: an\n    aggregate it lists cannot be rebuilt, nor take commands, with this layer.\n    Needs the event store's `changes_since` to find the aggregates (raises\n    RuntimeError without it)." ++
  (if k == 0 then "" else " Pass `legacy` (`legacy_event_schema` of the SQLite\n    stores) to have the schema of the events stored without one in the result.") ++ "\"\"\"\n" ++
  "    changes_since = getattr(store, \"changes_since\", None)\n" ++
  "    if changes_since is None:\n        raise RuntimeError(\"the event store does not list its changes (changes_since is missing): check_stored_events cannot find the aggregates\")\n" ++
  "    ids = list(dict.fromkeys(change.aggregate_id for change in changes_since(0)))\n" ++
  "    unreadable: List[UnreadableAggregate] = []\n" ++
  "    for aggregate_id in ids:\n        try:\n            store.load(aggregate_id)\n        except Exception as e:  # noqa: BLE001 - every failure to read is reported\n            unreadable.append(UnreadableAggregate(aggregate_id, str(e)))\n" ++
  (if k == 0 then "    return StoredEventCheck(len(ids), tuple(unreadable))\n" else "    return StoredEventCheck(len(ids), tuple(unreadable), legacy)\n")

def main (m : Model) (f : PythonIR.Facade) (nm : String → String) (eventCodec : Option (String × String)) : String :=
  let S := pascalStem m.stem
  let hasQ := !m.readModels.isEmpty
  header m "Composition root: the only module that knows every layer." ++ future ++ "import json\nfrom dataclasses import dataclass\nfrom typing import Any, List, Optional, Tuple\n\n" ++
  "from .adapters import schema\n" ++
  s!"from .adapters.controllers.{m.stem}_controller import {S}Controller, UseCases\nfrom .adapters.gateways.in_memory_event_store import InMemoryEventStore\n" ++
  (if hasQ then "from .adapters.gateways.in_memory_checkpoint_store import InMemoryCheckpointStore\nfrom .adapters.gateways.in_memory_read_model_store import InMemoryReadModelStore\n" else "") ++
  "from .adapters.gateways.sqlite import Connection, EventSchemaFingerprint, check_event_schemas, create_schema\n" ++
  (if hasQ then "from .adapters.gateways.sqlite_checkpoint_store import SqliteCheckpointStore\n" else "") ++
  "from .adapters.gateways.sqlite_event_store import SqliteEventStore\n" ++
  (if hasQ then "from .adapters.gateways.sqlite_read_model_store import SqliteReadModelStore\n" else "") ++
  "from .adapters.plain_json import from_plain, to_plain\n" ++
  "from .application import command_handler as handler\n" ++
  (if hasQ then "from .application.dispatcher import Dispatcher\nfrom .application.ports.checkpoint_store import CheckpointStore\n" else "") ++
  "from .application.ports.event_store import EventStore\n" ++
  String.join (m.queries.map fun (_, x) => s!"from .application.queries.{ident x.name} import {capFirst x.name}Interactor\n") ++
  (if hasQ then "from .application.read_models import Deferred, Projector, ReadModelStores, ReadModelUpdater\n" else "") ++
  String.join (m.useCases.map fun u => s!"from .application.usecases.{ident u.name} import {capFirst u.name}Interactor\n") ++
  (if eventCodec.isSome || m.schemas.length > 1 then s!"from .domain import {m.stem} as domain\n" else "") ++ "\n\n" ++
  (if hasQ then "def in_memory_read_models() -> ReadModelStores:\n    \"\"\"A fresh in-memory store for every read model.\"\"\"\n    return ReadModelStores(\n" ++
    String.join (m.readModels.map fun r => s!"        {snake r.name}=InMemoryReadModelStore(),\n") ++ "    )\n\n\n" ++
    "def create_dispatcher(\n    store: EventStore[handler.Event], read_models: ReadModelStores, checkpoints: Optional[CheckpointStore] = None\n) -> Dispatcher:\n" ++
    "    \"\"\"A dispatcher for these stores: it brings the read models up to date from\n    the event store, apart from the commands (ADR-0055). Call `run_once` as often\n    as you like.\"\"\"\n" ++
    "    return Dispatcher(store, Projector(store, read_models), InMemoryCheckpointStore() if checkpoints is None else checkpoints)\n\n\n" ++
    s!"def create_controller(\n    store: Optional[EventStore[handler.Event]] = None,\n    read_models: Optional[ReadModelStores] = None,\n    projection: str = \"sync\",\n) -> {S}Controller:\n" ++
    "    \"\"\"Wires the use cases and queries to the stores (in memory by default; pass\n    database adapters in production). With `projection` \"deferred\" a command does\n    not update the read models itself: a dispatcher on the same stores does.\"\"\"\n" ++
    "    if projection not in (\"sync\", \"deferred\"):\n        raise ValueError(\"projection must be 'sync' or 'deferred'\")\n" ++
    "    events: EventStore[handler.Event] = InMemoryEventStore() if store is None else store\n" ++
    "    models = in_memory_read_models() if read_models is None else read_models\n" ++
    "    projector: ReadModelUpdater = Projector(events, models) if projection == \"sync\" else Deferred()\n"
   else s!"def create_controller(store: Optional[EventStore[handler.Event]] = None) -> {S}Controller:\n" ++
    "    \"\"\"Wires the use cases to `store` (in memory by default; pass a database adapter in production).\"\"\"\n" ++
    "    events: EventStore[handler.Event] = InMemoryEventStore() if store is None else store\n") ++
  s!"    return {S}Controller(\n        UseCases(\n" ++
  String.join (m.useCases.map fun u => s!"            {ident u.name}=lambda output: {capFirst u.name}Interactor(events, {if hasQ then "projector, " else ""}output),\n") ++
  String.join (m.queries.map fun (r, x) => s!"            {ident x.name}=lambda output: {capFirst x.name}Interactor(models.{snake r.name}, output),\n") ++
  "        )\n    )\n" ++ storedEventCheck m.schemas.length ++ sqliteWiring m f nm eventCodec

def plainJson (m : Model) : String :=
  header m "Runtime of the plain JSON conversion (the same for every domain)." ++
  s!"from ..domain import {m.stem} as domain\n" ++ (include_str "cleanarch/plain_json.py")

/-- The conformance kit (ADR-0056); see `TS.conformance`. -/
-- The kit's checks include `eventStore.refusals` (ADR-0067).
def conformance (m : Model) : String :=
  let hasQ := !m.readModels.isEmpty
  header m "Conformance kit: checks stores (your adapters) against the runtime model (ADR-0056)." ++ future ++
  "import json\nimport threading\nfrom dataclasses import dataclass\nfrom typing import Any, Callable, Dict, List, Optional, Sequence, Tuple\n\n" ++
  "from ..adapters import schema\n" ++
  (if hasQ then "from ..adapters.gateways.in_memory_checkpoint_store import InMemoryCheckpointStore\n" else "") ++
  "from ..adapters.gateways.in_memory_event_store import InMemoryEventStore\nfrom ..adapters.gateways.sqlite import EventSchemaFingerprint\nfrom ..adapters.plain_json import from_plain, to_plain\n" ++
  "from ..application.ports import event_store as ports\n" ++
  (if hasQ then "from ..application.ports import read_model_store as read_model_ports\nfrom ..application.read_models import Projector, ReadModelStores\n" ++
    "from ..main import EVENT_SCHEMA_FINGERPRINTS, create_controller, create_dispatcher, in_memory_read_models\n" else "from ..main import EVENT_SCHEMA_FINGERPRINTS, create_controller\n") ++
  s!"\nENTRY = {q m.entry}\n# (name in the traces, attribute of ReadModelStores)\n" ++
  s!"READ_MODELS: Tuple[Tuple[str, str], ...] = ({String.join (m.readModels.map fun r => s!"({q r.name}, {q (snake r.name)}),")})\n" ++
  (if hasQ then
    "MODEL_DESCS: Dict[str, Any] = schema.READ_MODELS\n\n\n" ++
    "def _controller(events: Any, models: Any, projection: str) -> Any:\n    return create_controller(events, models, projection)\n\n\n" ++
    "def _projector(events: Any, models: Any) -> Any:\n    return Projector(events, models)\n\n\n" ++
    "def _dispatcher(events: Any, models: Any, checkpoints: Any) -> Any:\n    return create_dispatcher(events, models, checkpoints)\n\n\n" ++
    "def _in_memory_models() -> Any:\n    return in_memory_read_models()\n\n\n" ++
    "def _in_memory_checkpoints() -> Any:\n    return InMemoryCheckpointStore()\n\n\n" ++
    "def _stores(by_attribute: Dict[str, Any]) -> Any:\n    return ReadModelStores(**by_attribute)\n"
   else
    "MODEL_DESCS: Dict[str, Any] = {}\nread_model_ports: Any = None\n\n\n" ++
    "def _controller(events: Any, models: Any, projection: str) -> Any:\n    return create_controller(events)\n\n\n" ++
    "def _projector(events: Any, models: Any) -> Any:\n    return None\n\n\n" ++
    "def _dispatcher(events: Any, models: Any, checkpoints: Any) -> Any:\n    return None\n\n\n" ++
    "def _in_memory_models() -> Any:\n    return None\n\n\n" ++
    "def _in_memory_checkpoints() -> Any:\n    return None\n\n\n" ++
    "def _stores(by_attribute: Dict[str, Any]) -> Any:\n    return None\n") ++
  (include_str "cleanarch/adapter_conformance.py")

def files (m : Model) (f : PythonIR.Facade) (domainSrc : String) : Except String (List File) := do
  let fn (id : String) : Except String String :=
    match f.fns.find? (·.1 == id) with
    | some (_, s) => pure s
    | none => throw s!"--arch clean: the Python façade has no function for {id} (a type or name it uses is reserved or ambiguous)"
  let decide ← fn m.decideId
  let replay ← fn m.replayId
  unless PythonIR.isPyIdent m.stem do throw s!"--arch clean: '{m.stem}' is not usable as a Python module name"
  let mods := (m.useCases.map (·.name) ++ m.queries.map (·.2.name)).map ident
  unless mods.eraseDups.length == mods.length && mods.all (fun s => TSApi.isIdent s) do
    throw "--arch clean: two use cases would get the same Python module name"
  let fieldSets := m.useCases.map (·.fields.map (·.1)) ++ m.queries.map (·.2.fields.map (·.1))
  let attrs := fieldSets.all fun fs => PythonIR.attrsOk fs && !(fs.map snake).contains (idAttr m)
  unless attrs do throw "--arch clean: a command or query field cannot be a Python attribute (keyword or duplicate after snake_case)"
  for id in m.readModels.flatMap (fun r => [r.initialId, r.applyId] ++ r.queries.map (·.defId)) do
    let _ ← fn id
  let nm (id : String) : String := ((f.fns.find? (·.1 == id)).map (·.2)).getD ""
  unless m.readModels.all (fun r => PythonIR.isPyIdent (snake r.name)) do
    throw "--arch clean: a read model name cannot be a Python attribute"
  let qfiles ← m.queries.mapM fun (r, x) => do return (⟨s!"application/queries/{ident x.name}.py", ← query m f nm r x⟩ : File)
  let querySide : List File ← if m.readModels.isEmpty then pure [] else do
    pure ([⟨"application/ports/read_model_store.py", readModelStore m⟩,
      ⟨"application/read_models.py", ← readModels m f nm⟩,
      ⟨"application/queries/__init__.py", pkgInit m "One module per query."⟩] ++ qfiles ++
      [⟨"adapters/gateways/in_memory_read_model_store.py", inMemoryReadModelStore m⟩,
       ⟨"application/ports/checkpoint_store.py", checkpointStore m⟩,
       ⟨"application/dispatcher.py", dispatcher m⟩,
       ⟨"adapters/gateways/in_memory_checkpoint_store.py", inMemoryCheckpointStore m⟩,
       ⟨"adapters/gateways/sqlite_read_model_store.py", sqliteReadModelStore m⟩,
       ⟨"adapters/gateways/sqlite_checkpoint_store.py", sqliteCheckpointStore m⟩])
  let ucs ← m.useCases.mapM fun u => do return (⟨s!"application/usecases/{ident u.name}.py", ← useCase m f u⟩ : File)
  -- ADR-0057: the façade's JSON codec of the event type, when it has one
  let eventCodec : Option (String × String) :=
    ((f.aliases.find? (·.1 == m.event)).bind fun (_, a) => f.codecs.find? (·.1 == a)).map (·.2)
  return [
    ⟨"__init__.py", pkgInit m "Package root: domain (pure logic), application (use cases), adapters, main (composition root)."⟩,
    ⟨"domain/__init__.py", pkgInit m "Domain layer: the generated pure logic. Depends on nothing."⟩,
    ⟨s!"domain/{m.stem}.py", domainSrc⟩,
    ⟨"application/__init__.py", pkgInit m "Application layer: use cases and ports. Depends on the domain only."⟩,
    ⟨"application/ports/__init__.py", pkgInit m "Ports the application needs from the outside."⟩,
    ⟨"application/ports/event_store.py", eventStore m⟩,
    ⟨"application/command_handler.py", ← commandHandler m f decide replay⟩,
    ⟨"application/usecases/__init__.py", pkgInit m "One module per use case."⟩] ++ ucs ++ querySide ++ [
    ⟨"adapters/__init__.py", pkgInit m "Adapters layer: controllers, presenters, gateways. Depends on the application."⟩,
    ⟨"adapters/plain_json.py", plainJson m⟩,
    ⟨"adapters/schema.py", ← schema m f⟩,
    ⟨"adapters/presenters/__init__.py", pkgInit m "Presenters."⟩,
    ⟨s!"adapters/presenters/{m.stem}_presenter.py", presenter m⟩,
    ⟨"adapters/controllers/__init__.py", pkgInit m "Controllers."⟩,
    ⟨s!"adapters/controllers/{m.stem}_controller.py", controller m⟩,
    ⟨"adapters/gateways/__init__.py", pkgInit m "Gateways (implementations of the ports)."⟩,
    ⟨"adapters/gateways/in_memory_event_store.py", inMemoryEventStore m⟩,
    ⟨"adapters/gateways/sqlite.py", sqliteCommon m⟩,
    ⟨"adapters/gateways/sqlite_event_store.py", sqliteEventStore m⟩,
    ⟨"main.py", main m f nm eventCodec⟩,
    ⟨"conformance/__init__.py", pkgInit m "Conformance kit: checks adapters against the runtime model. Knows every layer; nothing depends on it."⟩,
    ⟨"conformance/adapter_conformance.py", conformance m⟩]

end Py

end DomainC.Backend.CleanArch
