import DomainC.Backend.TSApi
import DomainC.Backend.PythonIR
/-!
# Clean-architecture layout around a decider (ADR-0046)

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
open DomainC.IR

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
  deriving Inhabited

def capFirst := PythonIR.capFirst
def snake := PythonIR.snake
def q (s : String) : String := "\"" ++ s ++ "\""
def lines (xs : List String) : String := "\n".intercalate xs ++ "\n"

/-- `order_es` ↦ `OrderEs`. -/
def pascalStem (stem : String) : String := String.join ((stem.splitOn "_").map capFirst)

def need (what : String) : String :=
  s!"--arch clean needs a decider among the entry's IR definitions: `decide : State → Command → Except Error (List Event)` " ++
  s!"and `replay : List Event → State` ({what}). See docs/guide.md."

def analyze (entry stem : String) (defs : List Def) : Except String Model := do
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
  unless distinct (useCases.map (capFirst ·.name)) && distinct (useCases.map (snake ·.name)) do
    throw "--arch clean: two commands would get the same use case name (names must differ beyond letter case and underscores)"
  let fieldNames := useCases.flatMap (·.fields.map (·.1))
  let some idKey := ["aggregateId", "streamId", "aggregateKey", "domaincAggregateId"].find? fun k =>
      !fieldNames.contains k && !(fieldNames.map snake).contains (snake k)
    | throw "--arch clean: no free name for the aggregate id field"
  return { entry, stem, decideId := dec.id, replayId := rep.id, state, command, event, error, shape, useCases, idKey }

/-- Whether the plain JSON of a type can be `null` (an option around it then
needs the `{"some": …}` form). -/
partial def nullable : Ty → Bool
  | .unit | .option _ => true
  | t@(.named _ fs inner) => !t.isVariant && (inner.components fs.length).isNone && nullable inner
  | _ => false

structure File where
  path : String
  content : String

/-! ## TypeScript -/
namespace TS

def header (m : Model) (what : String) : String :=
  s!"// Generated by domainc (clean architecture, ADR-0046) for {m.entry}. Do not edit.\n// {what}\n" ++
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
/** The events of one aggregate and the version to expect when appending. */
export interface EventStream<E> {
  readonly events: ReadonlyArray<E>;
  readonly version: number;
}

export type AppendResult =
  | { readonly ok: true; readonly version: number }
  | { readonly ok: false; readonly actualVersion: number };

export interface EventStore<E> {
  load(aggregateId: string): Promise<EventStream<E>>;
  /** Appends only if the stream is still at `expectedVersion` (optimistic concurrency). */
  append(aggregateId: string, expectedVersion: number, events: ReadonlyArray<E>): Promise<AppendResult>;
}
"

def commandHandler (m : Model) (info : TSApi.Info) (decide replay : String) : String :=
  header m "The application rule shared by every command use case." ++ s!"import * as domain from \"../domain/{m.stem}.js\";
import type \{ EventStore } from \"./ports/event_store.js\";

export type State = {ty info m.state};
export type Command = {ty info m.command};
export type Event = {ty info m.event};
export type DomainError = {ty info m.error};
" ++ "
/** What a command use case reports to its output port. */
export type CommandOutputData =
  | { readonly kind: \"accepted\"; readonly aggregateId: string; readonly events: ReadonlyArray<Event>; readonly state: State; readonly version: number }
  | { readonly kind: \"rejected\"; readonly aggregateId: string; readonly error: DomainError }
  | { readonly kind: \"conflict\"; readonly aggregateId: string; readonly expectedVersion: number; readonly actualVersion: number };

/** Load the history, replay it, let the domain decide, append the new events. */
export async function execute(store: EventStore<Event>, aggregateId: string, command: Command): Promise<CommandOutputData> {
  const stream = await store.load(aggregateId);
" ++ s!"  const decision = domain.{decide}(domain.{replay}(stream.events), command);
" ++ "  if (decision._tag === \"Error\") return { kind: \"rejected\", aggregateId, error: decision.error };
  const appended = await store.append(aggregateId, stream.version, decision.value);
  if (!appended.ok) return { kind: \"conflict\", aggregateId, expectedVersion: stream.version, actualVersion: appended.actualVersion };
" ++ s!"  const state = domain.{replay}([...stream.events, ...decision.value]);
" ++ "  return { kind: \"accepted\", aggregateId, events: decision.value, state, version: appended.version };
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
  header m s!"Use case {u.name}: input data, ports and interactor." ++
  (if usesDomain then s!"import type * as domain from \"../../domain/{m.stem}.js\";\n" else "") ++
  "import * as handler from \"../command_handler.js\";\nimport type { EventStore } from \"../ports/event_store.js\";\n\n" ++
  s!"export interface {P}InputData \{\n  readonly {m.idKey}: string;\n" ++ String.join (fieldLines.map (· ++ "\n")) ++ "}\n\n" ++
  s!"export type {P}OutputData = handler.CommandOutputData;\n\n" ++
  s!"/** Input port: what the controller calls. */\nexport interface {P}InputPort \{\n  handle(input: {P}InputData): Promise<void>;\n}\n\n" ++
  s!"/** Output port: implemented by the presenter. */\nexport interface {P}OutputPort \{\n  complete(output: {P}OutputData): void;\n}\n\n" ++
  s!"export class {P}Interactor implements {P}InputPort \{\n  private readonly store: EventStore<handler.Event>;\n  private readonly output: {P}OutputPort;\n\n" ++
  s!"  constructor(store: EventStore<handler.Event>, output: {P}OutputPort) \{\n    this.store = store;\n    this.output = output;\n  }\n\n" ++
  s!"  async handle(input: {P}InputData): Promise<void> \{\n    const command: handler.Command = {commandExpr m u};\n" ++
  s!"    this.output.complete(await handler.execute(this.store, input.{m.idKey}, command));\n  }\n}\n"

def schema (m : Model) : String :=
  header m "Plain JSON shapes of the requests and of the view model's parts." ++
  "import type { PlainDesc, RecordDesc } from \"./plain_json.js\";\n\n" ++
  s!"/** The request field holding the aggregate id. */\nexport const idField = {q m.idKey};\n\n" ++
  s!"export const state: PlainDesc = {desc m.state};\n\nexport const event: PlainDesc = {desc m.event};\n\nexport const error: PlainDesc = {desc m.error};\n" ++
  String.join (m.useCases.map fun u =>
    s!"\n/** Input fields of use case {u.name} (the request also carries {q m.idKey}). */\nexport const {u.name}Input: RecordDesc = {recDesc u.fields};\n")

def presenter (m : Model) : String :=
  let S := pascalStem m.stem
  header m "Presenter: the output port of every use case; output data -> view model (plain JSON)." ++
  "import type * as handler from \"../../application/command_handler.js\";
import { toPlain, type JsonValue } from \"../plain_json.js\";
import * as schema from \"../schema.js\";

export type ViewModel =
  | { readonly status: \"accepted\"; readonly aggregateId: string; readonly version: number; readonly events: ReadonlyArray<JsonValue>; readonly state: JsonValue }
  | { readonly status: \"rejected\"; readonly aggregateId: string; readonly error: JsonValue }
  | { readonly status: \"conflict\"; readonly aggregateId: string; readonly expectedVersion: number; readonly actualVersion: number }
  | { readonly status: \"invalid\"; readonly message: string };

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
          state: toPlain(schema.state, output.state),
        };
        return;
      case \"rejected\":
        this.result = { status: \"rejected\", aggregateId: output.aggregateId, error: toPlain(schema.error, output.error) };
        return;
      case \"conflict\":
        this.result = { status: \"conflict\", aggregateId: output.aggregateId, expectedVersion: output.expectedVersion, actualVersion: output.actualVersion };
        return;
    }
  }

  viewModel(): ViewModel {
    if (this.result === undefined) throw new Error(\"no output was presented\");
    return this.result;
  }
}
"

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
  let cases := m.useCases.map fun u => s!"      case {q u.name}:\n        return this.{method u.name}(request);\n"
  header m "Controller: plain JSON request -> input data -> input port; returns the presenter's view model." ++
  String.join imports ++
  "import { parseRequest, type RecordDesc } from \"../plain_json.js\";\n" ++
  s!"import \{ {S}Presenter, type ViewModel } from \"../presenters/{m.stem}_presenter.js\";\n" ++
  "import * as schema from \"../schema.js\";\n\n" ++
  "/** How the controller gets a use case wired to the presenter of one request. */\nexport interface UseCases {\n" ++
  String.join factories ++ "}\n\n" ++
  s!"export const useCaseNames: ReadonlyArray<string> = {strs (m.useCases.map (·.name))};\n\n" ++
  s!"async function run(desc: RecordDesc, request: unknown, call: (input: Record<string, unknown>, presenter: {S}Presenter) => Promise<void>): Promise<ViewModel> \{\n" ++
  "  const parsed = parseRequest(schema.idField, desc, request);\n  if (!parsed.ok) return { status: \"invalid\", message: parsed.message };\n" ++
  s!"  const presenter = new {S}Presenter();\n  await call(parsed.value, presenter);\n  return presenter.viewModel();\n}\n\n" ++
  s!"export class {S}Controller \{\n  private readonly useCases: UseCases;\n\n  constructor(useCases: UseCases) \{\n    this.useCases = useCases;\n  }\n\n" ++
  String.join methods ++
  "  /** Routes by use case name (for a transport that carries the name as data). */\n" ++
  "  async dispatch(useCase: string, request: unknown): Promise<ViewModel> {\n    switch (useCase) {\n" ++ String.join cases ++
  "      default:\n        return { status: \"invalid\", message: `unknown use case: ${useCase}` };\n    }\n  }\n}\n"

def inMemoryEventStore (m : Model) : String :=
  header m "Gateway: an event store in memory (tests, examples). Replace it with a database adapter." ++
  "import type { AppendResult, EventStore, EventStream } from \"../../application/ports/event_store.js\";

export class InMemoryEventStore<E> implements EventStore<E> {
  private readonly streams = new Map<string, ReadonlyArray<E>>();

  async load(aggregateId: string): Promise<EventStream<E>> {
    const events = this.streams.get(aggregateId) ?? [];
    return { events, version: events.length };
  }

  async append(aggregateId: string, expectedVersion: number, events: ReadonlyArray<E>): Promise<AppendResult> {
    const current = this.streams.get(aggregateId) ?? [];
    if (current.length !== expectedVersion) return { ok: false, actualVersion: current.length };
    const next = [...current, ...events];
    this.streams.set(aggregateId, next);
    return { ok: true, version: next.length };
  }
}
"

def main (m : Model) : String :=
  let S := pascalStem m.stem
  header m "Composition root: the only module that knows every layer." ++
  "import type * as handler from \"./application/command_handler.js\";\nimport type { EventStore } from \"./application/ports/event_store.js\";\n" ++
  String.join (m.useCases.map fun u => s!"import \{ {capFirst u.name}Interactor } from \"./application/usecases/{snake u.name}.js\";\n") ++
  s!"import \{ {S}Controller } from \"./adapters/controllers/{m.stem}_controller.js\";\n" ++
  "import { InMemoryEventStore } from \"./adapters/gateways/in_memory_event_store.js\";\n\n" ++
  "/** Wires the use cases to `store` (in memory by default; pass a database adapter in production). */\n" ++
  s!"export function createController(store: EventStore<handler.Event> = new InMemoryEventStore<handler.Event>()): {S}Controller \{\n" ++
  s!"  return new {S}Controller(\{\n" ++
  String.join (m.useCases.map fun u => s!"    {u.name}: (output) => new {capFirst u.name}Interactor(store, output),\n") ++
  "  });\n}\n"

def plainJson (m : Model) : String :=
  header m "Runtime of the plain JSON conversion (the same for every domain)." ++ (include_str "cleanarch/plain_json.ts")

def files (m : Model) (info : TSApi.Info) (domainSrc : String) : Except String (List File) := do
  let fn (id : String) : Except String String :=
    match info.fns.find? (·.1 == id) with
    | some (_, s) => pure s
    | none => throw s!"--arch clean: the TypeScript façade has no short name for {id} (reserved or ambiguous name)"
  let decide ← fn m.decideId
  let replay ← fn m.replayId
  let methods := m.useCases.map (method ·.name)
  unless methods.eraseDups.length == methods.length do
    throw "--arch clean: two use cases would get the same controller method name"
  return [
    ⟨s!"domain/{m.stem}.ts", domainSrc⟩,
    ⟨"application/ports/event_store.ts", eventStore m⟩,
    ⟨"application/command_handler.ts", commandHandler m info decide replay⟩] ++
    (m.useCases.map fun u => ⟨s!"application/usecases/{snake u.name}.ts", useCase m info u⟩) ++ [
    ⟨"adapters/plain_json.ts", plainJson m⟩,
    ⟨"adapters/schema.ts", schema m⟩,
    ⟨s!"adapters/presenters/{m.stem}_presenter.ts", presenter m⟩,
    ⟨s!"adapters/controllers/{m.stem}_controller.ts", controller m⟩,
    ⟨"adapters/gateways/in_memory_event_store.ts", inMemoryEventStore m⟩,
    ⟨"main.ts", main m⟩]

end TS

/-! ## Python -/
namespace Py

def header (m : Model) (what : String) : String :=
  s!"# Generated by domainc (clean architecture, ADR-0046) for {m.entry}. Do not edit.\n# {what}\n" ++
  "# Glue without business rules; not verified (the proofs cover the model).\n"

def future : String := "from __future__ import annotations\n\n"

/-- Module / method name: snake_case, with `_` appended to a Python keyword
or a name the generated code uses itself. -/
def ident (n : String) : String :=
  let s := snake n
  if PythonIR.pyKeywords.contains s || ["dispatch", "handler", "domain", "schema"].contains s then s ++ "_" else s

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
from typing import Generic, Protocol, Sequence, TypeVar, Union

E = TypeVar(\"E\")


@dataclass(frozen=True)
class EventStream(Generic[E]):
    \"\"\"The events of one aggregate and the version to expect when appending.\"\"\"

    events: Sequence[E]
    version: int


@dataclass(frozen=True)
class Appended:
    version: int


@dataclass(frozen=True)
class VersionConflict:
    actual_version: int


AppendResult = Union[Appended, VersionConflict]


class EventStore(Protocol[E]):
    def load(self, aggregate_id: str) -> EventStream[E]: ...

    def append(self, aggregate_id: str, expected_version: int, events: Sequence[E]) -> AppendResult:
        \"\"\"Appends only if the stream is still at `expected_version` (optimistic concurrency).\"\"\"
        ...
"

def commandHandler (m : Model) (f : PythonIR.Facade) (decide replay : String) : Except String String := do
  return header m "The application rule shared by every command use case." ++ future ++
    "from dataclasses import dataclass\nfrom typing import Sequence, Union\n\n" ++
    s!"from ..domain import {m.stem} as domain\nfrom .ports.event_store import EventStore, VersionConflict\n\n" ++
    s!"State = {← ty f m.state}\nCommand = {← ty f m.command}\nEvent = {← ty f m.event}\nDomainError = {← ty f m.error}\n" ++ "

@dataclass(frozen=True)
class Accepted:
    aggregate_id: str
    events: Sequence[Event]
    state: State
    version: int


@dataclass(frozen=True)
class Rejected:
    aggregate_id: str
    error: DomainError


@dataclass(frozen=True)
class Conflict:
    aggregate_id: str
    expected_version: int
    actual_version: int


#: What a command use case reports to its output port.
CommandOutputData = Union[Accepted, Rejected, Conflict]


def execute(store: EventStore[Event], aggregate_id: str, command: Command) -> CommandOutputData:
    \"\"\"Load the history, replay it, let the domain decide, append the new events.\"\"\"
    stream = store.load(aggregate_id)
    history = tuple(stream.events)
" ++ s!"    decision = domain.{decide}(domain.{replay}(history), command)
    if isinstance(decision, domain.Err):
        return Rejected(aggregate_id, decision.error)
    events = tuple(decision.value)
    appended = store.append(aggregate_id, stream.version, events)
    if isinstance(appended, VersionConflict):
        return Conflict(aggregate_id, stream.version, appended.actual_version)
    return Accepted(aggregate_id, events, domain.{replay}(history + events), appended.version)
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
  return header m s!"Use case {u.name}: input data, ports and interactor." ++ future ++
    "from dataclasses import dataclass\nfrom typing import Protocol" ++ (if seq then ", Sequence" else "") ++ "\n\n" ++
    s!"from ...domain import {m.stem} as domain\nfrom .. import command_handler as handler\nfrom ..ports.event_store import EventStore\n\n\n" ++
    s!"@dataclass(frozen=True)\nclass {P}InputData:\n    {idAttr m}: str\n" ++ String.join fieldLines ++ "\n\n" ++
    s!"{P}OutputData = handler.CommandOutputData\n\n\n" ++
    s!"class {P}InputPort(Protocol):\n    \"\"\"Input port: what the controller calls.\"\"\"\n\n    def handle(self, input_data: {P}InputData) -> None: ...\n\n\n" ++
    s!"class {P}OutputPort(Protocol):\n    \"\"\"Output port: implemented by the presenter.\"\"\"\n\n    def complete(self, output_data: {P}OutputData) -> None: ...\n\n\n" ++
    s!"class {P}Interactor:\n    def __init__(self, store: EventStore[handler.Event], output: {P}OutputPort) -> None:\n" ++
    "        self._store = store\n        self._output = output\n\n" ++
    s!"    def handle(self, input_data: {P}InputData) -> None:\n        command: handler.Command = {← commandExpr m f u}\n" ++
    s!"        self._output.complete(handler.execute(self._store, input_data.{idAttr m}, command))\n"

def schema (m : Model) (f : PythonIR.Facade) : Except String String := do
  let inputs ← m.useCases.mapM fun u => do
    let ds ← u.fields.mapM fun (_, t) => desc f t
    return s!"\n#: Input fields of use case {u.name} (the request also carries {q m.idKey}).\n{PythonIR.upperSnake u.name}_INPUT: Any = (\"rec\", {strs (u.fields.map (·.1))}, {PythonIR.pyTuple ds}, " ++
      s!"{ident u.name}.{capFirst u.name}InputData, {strs (u.fields.map fun (n, _) => snake n)})\n"
  return header m "Plain JSON shapes of the requests and of the view model's parts." ++ future ++ "from typing import Any\n\n" ++
    s!"from ..application.usecases import {", ".intercalate (m.useCases.map (ident ·.name))}\nfrom ..domain import {m.stem} as domain\n\n" ++
    s!"#: The request field holding the aggregate id.\nID_FIELD = {q m.idKey}\n\n" ++
    s!"STATE: Any = {← desc f m.state}\n\nEVENT: Any = {← desc f m.event}\n\nERROR: Any = {← desc f m.error}\n" ++ String.join inputs

def presenter (m : Model) : String :=
  let S := pascalStem m.stem
  header m "Presenter: the output port of every use case; output data -> view model (plain JSON)." ++ future ++
  "from typing import Any, Dict, Optional

from ...application import command_handler as handler
from .. import schema
from ..plain_json import to_plain

#: status \"accepted\" | \"rejected\" | \"conflict\" | \"invalid\" and its fields; json.dumps gives the text.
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
            }
        elif isinstance(output_data, handler.Rejected):
            self._view_model = {
                \"status\": \"rejected\",
                \"aggregateId\": output_data.aggregate_id,
                \"error\": to_plain(schema.ERROR, output_data.error),
            }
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
"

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
  let routes := m.useCases.map fun u => s!"            {q u.name}: self.{ident u.name},\n"
  header m "Controller: plain JSON request -> input data -> input port; returns the presenter's view model." ++ future ++
  "from dataclasses import dataclass\nfrom typing import Any, Callable, Tuple\n\n" ++ String.join imports ++
  s!"from .. import schema\nfrom ..plain_json import PlainJsonError, parse_request\nfrom ..presenters.{m.stem}_presenter import {S}Presenter, ViewModel\n\n" ++
  s!"USE_CASE_NAMES: Tuple[str, ...] = {strs (m.useCases.map (·.name))}\n\n\n" ++
  "@dataclass(frozen=True)\nclass UseCases:\n    \"\"\"How the controller gets a use case wired to the presenter of one request.\"\"\"\n\n" ++
  String.join factories ++ "\n\n" ++
  "def _run(desc: Any, request: Any, make: Callable[[Any], Any]) -> ViewModel:\n    try:\n        input_data = parse_request(schema.ID_FIELD, desc, request)\n" ++
  "    except PlainJsonError as ex:\n        return {\"status\": \"invalid\", \"message\": str(ex)}\n" ++
  s!"    presenter = {S}Presenter()\n    make(presenter).handle(input_data)\n    return presenter.view_model()\n\n\n" ++
  s!"class {S}Controller:\n    def __init__(self, use_cases: UseCases) -> None:\n        self._use_cases = use_cases\n\n" ++
  String.join methods ++
  "    def dispatch(self, use_case: str, request: Any) -> ViewModel:\n        \"\"\"Routes by use case name (for a transport that carries the name as data).\"\"\"\n" ++
  "        routes = {\n" ++ String.join routes ++ "        }\n        method = routes.get(use_case)\n        if method is None:\n" ++
  "            return {\"status\": \"invalid\", \"message\": \"unknown use case: \" + use_case}\n        return method(request)\n"

def inMemoryEventStore (m : Model) : String :=
  header m "Gateway: an event store in memory (tests, examples). Replace it with a database adapter." ++ future ++
  "from typing import Dict, Generic, Sequence, Tuple, TypeVar

from ...application.ports.event_store import Appended, AppendResult, EventStream, VersionConflict

E = TypeVar(\"E\")


class InMemoryEventStore(Generic[E]):
    def __init__(self) -> None:
        self._streams: Dict[str, Tuple[E, ...]] = {}

    def load(self, aggregate_id: str) -> EventStream[E]:
        events = self._streams.get(aggregate_id, ())
        return EventStream(events, len(events))

    def append(self, aggregate_id: str, expected_version: int, events: Sequence[E]) -> AppendResult:
        current = self._streams.get(aggregate_id, ())
        if len(current) != expected_version:
            return VersionConflict(len(current))
        updated = current + tuple(events)
        self._streams[aggregate_id] = updated
        return Appended(len(updated))
"

def main (m : Model) : String :=
  let S := pascalStem m.stem
  header m "Composition root: the only module that knows every layer." ++ future ++ "from typing import Optional\n\n" ++
  s!"from .adapters.controllers.{m.stem}_controller import {S}Controller, UseCases\nfrom .adapters.gateways.in_memory_event_store import InMemoryEventStore\n" ++
  "from .application import command_handler as handler\nfrom .application.ports.event_store import EventStore\n" ++
  String.join (m.useCases.map fun u => s!"from .application.usecases.{ident u.name} import {capFirst u.name}Interactor\n") ++ "\n\n" ++
  s!"def create_controller(store: Optional[EventStore[handler.Event]] = None) -> {S}Controller:\n" ++
  "    \"\"\"Wires the use cases to `store` (in memory by default; pass a database adapter in production).\"\"\"\n" ++
  "    events: EventStore[handler.Event] = InMemoryEventStore() if store is None else store\n" ++
  s!"    return {S}Controller(\n        UseCases(\n" ++
  String.join (m.useCases.map fun u => s!"            {ident u.name}=lambda output: {capFirst u.name}Interactor(events, output),\n") ++
  "        )\n    )\n"

def plainJson (m : Model) : String :=
  header m "Runtime of the plain JSON conversion (the same for every domain)." ++
  s!"from ..domain import {m.stem} as domain\n" ++ (include_str "cleanarch/plain_json.py")

def files (m : Model) (f : PythonIR.Facade) (domainSrc : String) : Except String (List File) := do
  let fn (id : String) : Except String String :=
    match f.fns.find? (·.1 == id) with
    | some (_, s) => pure s
    | none => throw s!"--arch clean: the Python façade has no function for {id} (a type or name it uses is reserved or ambiguous)"
  let decide ← fn m.decideId
  let replay ← fn m.replayId
  unless PythonIR.isPyIdent m.stem do throw s!"--arch clean: '{m.stem}' is not usable as a Python module name"
  let mods := m.useCases.map (ident ·.name)
  unless mods.eraseDups.length == mods.length && mods.all (fun s => TSApi.isIdent s) do
    throw "--arch clean: two use cases would get the same Python module name"
  let attrs := m.useCases.all fun u => PythonIR.attrsOk (u.fields.map (·.1)) && !(u.fields.map fun (n, _) => snake n).contains (idAttr m)
  unless attrs do throw "--arch clean: a command field cannot be a Python attribute (keyword or duplicate after snake_case)"
  let ucs ← m.useCases.mapM fun u => do return (⟨s!"application/usecases/{ident u.name}.py", ← useCase m f u⟩ : File)
  return [
    ⟨"__init__.py", pkgInit m "Package root: domain (pure logic), application (use cases), adapters, main (composition root)."⟩,
    ⟨"domain/__init__.py", pkgInit m "Domain layer: the generated pure logic. Depends on nothing."⟩,
    ⟨s!"domain/{m.stem}.py", domainSrc⟩,
    ⟨"application/__init__.py", pkgInit m "Application layer: use cases and ports. Depends on the domain only."⟩,
    ⟨"application/ports/__init__.py", pkgInit m "Ports the application needs from the outside."⟩,
    ⟨"application/ports/event_store.py", eventStore m⟩,
    ⟨"application/command_handler.py", ← commandHandler m f decide replay⟩,
    ⟨"application/usecases/__init__.py", pkgInit m "One module per use case."⟩] ++ ucs ++ [
    ⟨"adapters/__init__.py", pkgInit m "Adapters layer: controllers, presenters, gateways. Depends on the application."⟩,
    ⟨"adapters/plain_json.py", plainJson m⟩,
    ⟨"adapters/schema.py", ← schema m f⟩,
    ⟨"adapters/presenters/__init__.py", pkgInit m "Presenters."⟩,
    ⟨s!"adapters/presenters/{m.stem}_presenter.py", presenter m⟩,
    ⟨"adapters/controllers/__init__.py", pkgInit m "Controllers."⟩,
    ⟨s!"adapters/controllers/{m.stem}_controller.py", controller m⟩,
    ⟨"adapters/gateways/__init__.py", pkgInit m "Gateways (implementations of the ports)."⟩,
    ⟨"adapters/gateways/in_memory_event_store.py", inMemoryEventStore m⟩,
    ⟨"main.py", main m⟩]

end Py

end DomainC.Backend.CleanArch
