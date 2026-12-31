
// ---- the same for every domain from here on ----

/** A read model store, whatever its model (what the checks need of it). */
export interface AnyReadModelStore {
  load(aggregateId: string): Promise<{ readonly generation: number; readonly snapshot: { readonly model: unknown; readonly position: number } | undefined }>;
  save(aggregateId: string, expectedGeneration: number, expectedPosition: number, snapshot: { readonly model: unknown; readonly position: number }): Promise<boolean>;
  discard?(aggregateId: string): Promise<void>;
}

export interface AnyCheckpointStore {
  load(name: string): Promise<number>;
  save(name: string, sequence: number): Promise<void>;
}

/** The stores under test, over one storage. */
export interface StoreSet {
  readonly events: EventStore<Event>;
  /** Required when the domain has read models. */
  readonly readModels?: Stores;
  /** Checked when given; the dispatcher of the traces uses it. */
  readonly checkpoints?: AnyCheckpointStore;
  /** The same storage opened again, as a restarted process or a second
  connection would open it. Without it the durability checks are skipped,
  and the concurrent writers of the checks share one set of stores. */
  reopen?(): Promise<StoreSet>;
  close?(): Promise<void>;
  /** Optional (ADR-0062): checks the event schema fingerprints recorded in the
  storage against `fingerprints` (versions 1 to k, in order), records those
  missing, and throws, recording nothing, when a version is recorded with
  another fingerprint or a version not given is recorded. The generated
  SQLite stores do it when opened (`checkEventSchemas` of
  `adapters/gateways/sqlite`, with the layer's `EVENT_SCHEMA_FINGERPRINTS`). */
  checkEventSchemas?(fingerprints: ReadonlyArray<{ readonly version: number; readonly type: string; readonly sha256: string }>): Promise<void> | void;
  /** Optional (ADR-0065): checks the fingerprints as `checkEventSchemas` does
  and returns the event schema of the events stored without one (versions 1
  and 2 of the stored shape), deciding and recording it when none is recorded;
  `declared`: the domain's `legacy_event_schema`, refused (throws, recording
  nothing) when another one is recorded. Undefined when `fingerprints` is
  empty. The generated SQLite stores do it when opened (`checkEventSchemas` of
  `adapters/gateways/sqlite` with its third argument). */
  legacyEventSchema?(
    fingerprints: ReadonlyArray<{ readonly version: number; readonly type: string; readonly sha256: string }>,
    declared?: number,
  ): Promise<number | undefined> | number | undefined;
}

/** Makes new, empty stores. Called once per trace and once per check. */
export type Subject = () => Promise<StoreSet> | StoreSet;

export interface Check {
  readonly id: string;
  /** The requirement on adapters this check is about. */
  readonly requirement: string;
  readonly status: "passed" | "failed" | "skipped";
  /** Why it failed or was skipped. */
  readonly detail: string;
}

export interface Report {
  /** No step of a trace differs from the model and no check failed. */
  readonly ok: boolean;
  readonly traces: number;
  readonly steps: number;
  /** Steps of the traces after which the stores differ from the model. */
  readonly failures: number;
  readonly outcomes: { readonly [outcome: string]: number };
  readonly checks: ReadonlyArray<Check>;
  /** The first differences, for a person to read. */
  readonly messages: ReadonlyArray<string>;
}

interface Controller {
  dispatch(useCase: string, request: unknown): Promise<{ readonly status: string }>;
}
interface Updater {
  project(aggregateId: string, fromVersion: number, events: ReadonlyArray<Event>): Promise<boolean>;
  rebuild(aggregateId: string): Promise<boolean>;
  rebuildAll(): Promise<{ readonly aggregates: number; readonly current: boolean }>;
}
interface Rounds {
  runOnce(): Promise<{ readonly changes: number; readonly checkpoint: number; readonly current: boolean }>;
}
interface Wiring {
  controller(events: EventStore<Event>, models: Stores | undefined, projection: "sync" | "deferred"): Controller;
  projector(events: EventStore<Event>, models: Stores): Updater | undefined;
  dispatcher(events: EventStore<Event>, models: Stores, checkpoints: AnyCheckpointStore | undefined): Rounds | undefined;
  inMemoryModels(): Stores | undefined;
  inMemoryCheckpoints(): AnyCheckpointStore | undefined;
}

interface Snapshot {
  readonly model: unknown;
  readonly position: number;
}
/** What a read model store answers: the generation, and the snapshot stored in it. */
interface Stored {
  readonly generation: number;
  readonly snapshot: Snapshot | undefined;
}
interface Step {
  readonly op: string;
  readonly proc: number;
  readonly outcome?: string;
  readonly useCase?: string;
  readonly request?: { readonly [field: string]: unknown };
  readonly commandId?: string;
  readonly message?: number;
  readonly expect: {
    readonly version: number;
    readonly appended: ReadonlyArray<unknown>;
    readonly readModels: { readonly [name: string]: { readonly position: number; readonly model?: unknown } };
  };
}
interface Fixtures {
  readonly kind: string;
  readonly entry: string;
  readonly idField: string;
  readonly commandIdField: string;
  readonly processes: number;
  readonly readModels: ReadonlyArray<string>;
  readonly traces: ReadonlyArray<{ readonly steps: ReadonlyArray<Step> }>;
}

function canonical(v: unknown): unknown {
  if (Array.isArray(v)) return v.map(canonical);
  if (v !== null && typeof v === "object") {
    const o = v as { readonly [key: string]: unknown };
    return Object.fromEntries(Object.keys(o).sort().map((k) => [k, canonical(o[k])]));
  }
  return v;
}
/** For messages and comparisons; domain values may hold bigints. */
const show = (v: unknown): string => JSON.stringify(canonical(v), (_key, x: unknown) => (typeof x === "bigint" ? `${x}n` : x)) ?? "undefined";
const same = (a: unknown, b: unknown): boolean => show(a) === show(b);
const text = (e: unknown): string => (e instanceof Error ? e.message : String(e));

function storeOf(stores: Stores, name: string): AnyReadModelStore {
  const s = (stores as unknown as { readonly [name: string]: AnyReadModelStore | undefined })[name];
  if (s === undefined) throw new Error(`the stores under test have no read model store "${name}"`);
  return s;
}
const asStores = (o: { readonly [name: string]: AnyReadModelStore }): Stores => o as unknown as Stores;
const eventPlain = (e: Event): unknown => toPlain(schema.event, e);
const eventsPlain = (es: ReadonlyArray<Event>): unknown => es.map(eventPlain);

async function open(subject: Subject): Promise<StoreSet> {
  const set = await subject();
  if (READ_MODELS.length > 0 && set.readModels === undefined) {
    throw new Error("the domain has read models: the stores under test need `readModels`");
  }
  return set;
}

/** The in-memory stores of the layout, as a subject. */
export const inMemory: Subject = () => {
  const readModels = wiring.inMemoryModels();
  const events = new InMemoryEventStore<Event>();
  const checkpoints = wiring.inMemoryCheckpoints();
  if (readModels === undefined) return { events };
  return checkpoints === undefined ? { events, readModels } : { events, readModels, checkpoints };
};

class Tally {
  steps = 0;
  failures = 0;
  readonly outcomes: { [outcome: string]: number } = {};
  readonly messages: string[] = [];
  note(message: string): void {
    if (this.messages.length < 20) this.messages.push(message);
  }
  fail(t: number, k: number, what: string, got: unknown, want: unknown): void {
    this.failures++;
    this.note(`trace ${t} step ${k}: ${what}: got ${show(got)}, want ${show(want)}`);
  }
  saw(outcome: string | undefined): void {
    if (outcome !== undefined) this.outcomes[outcome] = (this.outcomes[outcome] ?? 0) + 1;
  }
}

/** The traces of the runtime model on the generated layers over the stores
under test. Every process sees the stores through proxies that answer reads
from the process's own copy (so it can act on stale data, as in the model)
and pass the conditional writes through to the stores. A read model is lost
by discarding it (the generation advances, as in the model); it is damaged
by saving something else in its place (the generation stays). After every step the
stores must contain what the model says. */
async function replay(fx: Fixtures, subject: Subject, tally: Tally): Promise<void> {
  const id = "aggregate-1";
  for (let t = 0; t < fx.traces.length; t++) {
    const set = await open(subject);
    const events = set.events;
    const models = set.readModels;
    type State = { known: ReadonlyArray<Event>; snaps: { [name: string]: Stored | undefined } };
    const procs: { readonly state: State; readonly controller: Controller; readonly projector: Updater | undefined }[] = [];
    for (let i = 0; i < fx.processes; i++) {
      const state: State = { known: [], snaps: {} };
      const find = events.findCommand === undefined ? undefined : (a: string, c: string) => (events.findCommand as NonNullable<typeof events.findCommand>)(a, c);
      const base = {
        load: async (): Promise<EventStream<Event>> => ({ events: state.known, version: state.known.length }),
        append: async (aggregateId: string, expected: number, evs: ReadonlyArray<Event>, commandId?: string): Promise<AppendResult<Event>> => {
          const r = await events.append(aggregateId, expected, evs, commandId);
          if (r.ok) state.known = [...state.known, ...evs];
          return r;
        },
      };
      // which command ids are recorded is asked of the store itself
      const eventProxy: EventStore<Event> = find === undefined ? base : { ...base, findCommand: find };
      const modelProxies =
        models === undefined
          ? undefined
          : asStores(
              Object.fromEntries(
                READ_MODELS.map((name): [string, AnyReadModelStore] => [
                  name,
                  {
                    // a process that has read nothing holds no snapshot, of generation 0
                    load: async () => state.snaps[name] ?? { generation: 0, snapshot: undefined },
                    save: (a, generation, expected, snapshot) => storeOf(models, name).save(a, generation, expected, snapshot),
                    // a process that discards the read model then reads what is left: nothing, in the new generation
                    discard: async (a) => {
                      await storeOf(models, name).discard?.(a);
                      state.snaps[name] = await storeOf(models, name).load(a);
                    },
                  },
                ]),
              ),
            );
      procs.push({
        state,
        controller: wiring.controller(eventProxy, modelProxies, "sync"),
        projector: modelProxies === undefined ? undefined : wiring.projector(eventProxy, modelProxies),
      });
    }
    // the dispatcher works on the stores themselves (it reads fresh)
    const dispatcher = models === undefined ? undefined : wiring.dispatcher(events, models, set.checkpoints);
    // the notification of every accepted append (version before, events)
    const notifications: { from: number; events: ReadonlyArray<Event> }[] = [];
    let version = 0;
    const steps = (fx.traces[t] as Fixtures["traces"][number]).steps;
    for (let k = 0; k < steps.length; k++) {
      const step = steps[k] as Step;
      const proc = procs[step.proc];
      const p = proc?.state;
      tally.steps++;
      try {
        if (step.op === "readStream" && p !== undefined) {
          p.known = [...(await events.load(id)).events];
        } else if (step.op === "readSnap" && p !== undefined) {
          if (models !== undefined) for (const name of READ_MODELS) p.snaps[name] = await storeOf(models, name).load(id);
        } else if (step.op === "save" && proc !== undefined) {
          if (proc.projector !== undefined) await proc.projector.project(id, -1, []);
        } else if (step.op === "dispatch" && dispatcher !== undefined) {
          const r = await dispatcher.runOnce();
          tally.saw(step.outcome);
          if (r.changes > 0 !== (step.outcome === "dispatched") || !r.current) tally.fail(t, k, "dispatcher round", r, step.outcome);
        } else if (step.op === "deliver" && p !== undefined && proc?.projector !== undefined) {
          // a notification arrives (again, late, or out of order). If it fits
          // the process's snapshots it is applied as it is, and the process
          // then knows the stream up to its end; otherwise the Projector
          // catches up from what the process knows.
          const n = notifications[step.message ?? -1];
          if (n === undefined) throw new Error(`no notification ${step.message}`);
          const fits = READ_MODELS.every((name) => (p.snaps[name]?.snapshot?.position ?? 0) === n.from);
          if (fits) p.known = (await events.load(id)).events.slice(0, n.from + n.events.length);
          if ((step.outcome === "delivered") !== fits) tally.fail(t, k, "whether the notification fits", fits, step.outcome);
          tally.saw(step.outcome);
          await proc.projector.project(id, n.from, n.events);
        } else if (step.op === "crash" && p !== undefined) {
          // the process restarts with nothing in hand; what it wrote stays stored
          p.known = [];
          p.snaps = {};
        } else if (step.op === "damageReadModel" && models !== undefined) {
          // ADR-0058: the stored read models are replaced by what the model says
          // they now are (damage of some kind), in the generation they are in
          for (const name of READ_MODELS) {
            const want = step.expect.readModels[name];
            const desc = MODEL_DESCS[name];
            const parsed = want === undefined || desc === undefined ? undefined : fromPlain(desc, want.model);
            if (want === undefined || parsed === undefined || !parsed.ok) throw new Error(`no damaged read model "${name}" in the trace`);
            const now = await storeOf(models, name).load(id);
            if (!(await storeOf(models, name).save(id, now.generation, now.snapshot?.position ?? 0, { model: parsed.value, position: want.position }))) throw new Error("a save at the generation and position just read was refused");
          }
          tally.saw(step.outcome);
        } else if (step.op === "rebuild" && p !== undefined && proc?.projector !== undefined) {
          // ADR-0058: the process discards the read models and catches up from nothing, reading the stream now
          p.known = [...(await events.load(id)).events];
          await proc.projector.rebuild(id);
          tally.saw(step.outcome);
        } else if (step.op === "loseReadModel") {
          // the stored read models are gone (discarded); the events are not
          if (models !== undefined) for (const name of READ_MODELS) await storeOf(models, name).discard?.(id);
        } else if (step.op === "command" && proc !== undefined && step.useCase !== undefined) {
          const request: { [field: string]: unknown } = { ...step.request, [fx.idField]: id };
          if (step.commandId !== undefined) request[fx.commandIdField] = step.commandId;
          const vm = await proc.controller.dispatch(step.useCase, request);
          tally.saw(step.outcome);
          if (vm.status !== step.outcome) tally.fail(t, k, `status of ${step.useCase}`, vm, step.outcome);
          if (vm.status === "accepted") {
            const after = await events.load(id);
            notifications.push({ from: version, events: after.events.slice(version) });
          }
        } else {
          tally.fail(t, k, "a step this version does not know", step.op, "readStream | readSnap | save | command | deliver | dispatch | crash | loseReadModel | damageReadModel | rebuild");
        }
        // what the stores contain now
        const stream = await events.load(id);
        if (stream.version !== step.expect.version) tally.fail(t, k, "version", stream.version, step.expect.version);
        const appended = stream.events.slice(version).map(eventPlain);
        if (!same(appended, step.expect.appended)) tally.fail(t, k, "appended events", appended, step.expect.appended);
        version = stream.version;
        if (models !== undefined) {
          for (const name of READ_MODELS) {
            const want = step.expect.readModels[name];
            const snapshot = (await storeOf(models, name).load(id)).snapshot;
            const desc = MODEL_DESCS[name];
            if (want === undefined || desc === undefined) throw new Error(`the traces do not know the read model "${name}"`);
            const got = snapshot === undefined ? { position: 0 } : { position: snapshot.position, model: toPlain(desc, snapshot.model) };
            if (got.position !== want.position || (snapshot !== undefined && !same(got.model, want.model))) tally.fail(t, k, `read model ${name}`, got, want);
          }
        }
      } catch (e) {
        tally.fail(t, k, `${step.op} threw`, text(e), "no exception");
      }
    }
    if (set.close !== undefined) await set.close();
  }
}

class Mismatch extends Error {}
function expect(condition: boolean, what: string): void {
  if (!condition) throw new Mismatch(what);
}
const SKIP = "skip: ";

/** Events and read models to store: taken from the traces (a store does not
look into them, so any will do). */
function samples(fx: Fixtures): { events: Event[]; models: { [name: string]: unknown[] } } {
  const events: Event[] = [];
  const models: { [name: string]: unknown[] } = {};
  const seen = new Set<string>();
  for (const trace of fx.traces) {
    for (const step of trace.steps) {
      for (const plain of step.expect.appended) {
        const parsed = fromPlain(schema.event, plain);
        if (parsed.ok && events.length < 12) events.push(parsed.value as Event);
      }
      for (const name of READ_MODELS) {
        const plain = step.expect.readModels[name]?.model;
        const desc = MODEL_DESCS[name];
        const key = name + show(plain);
        if (plain === undefined || desc === undefined || seen.has(key)) continue;
        seen.add(key);
        const parsed = fromPlain(desc, plain);
        const list = (models[name] ??= []);
        if (parsed.ok && list.length < 12) list.push(parsed.value);
      }
    }
  }
  return { events, models };
}

/** The requirements on adapters, one check each, on the stores directly. */
async function directChecks(fx: Fixtures, subject: Subject, checks: Check[]): Promise<void> {
  const { events: evs, models: mods } = samples(fx);
  const ev = (i: number): Event => evs[i % evs.length] as Event;
  const run = async (id: string, requirement: string, body: (set: StoreSet) => Promise<string | void>): Promise<void> => {
    let set: StoreSet | undefined;
    try {
      if (evs.length === 0) throw new Mismatch("the traces append no event to store");
      set = await open(subject);
      const r = await body(set);
      if (typeof r === "string" && r.startsWith(SKIP)) checks.push({ id, requirement, status: "skipped", detail: r.slice(SKIP.length) });
      else checks.push({ id, requirement, status: "passed", detail: "" });
    } catch (e) {
      checks.push({ id, requirement, status: "failed", detail: e instanceof Mismatch ? e.message : `threw: ${text(e)}` });
    }
    try {
      if (set?.close !== undefined) await set.close();
    } catch {
      // closing is not what is checked
    }
  };
  /** One set of stores per concurrent writer: other connections when the subject can reopen. */
  const writers = async (set: StoreSet, n: number): Promise<StoreSet[]> => {
    const out: StoreSet[] = [];
    for (let i = 0; i < n; i++) out.push(set.reopen === undefined ? set : await set.reopen());
    return out;
  };
  const N = 6;

  await run("eventStore.allOrNothing", "event store: the events of one append (and its command id) become visible together or not at all", async (set) => {
    const es = set.events;
    const ids = es.findCommand !== undefined;
    const first = await es.append("a", 0, [ev(0), ev(1), ev(2)], ids ? "k1" : undefined);
    expect(first.ok && first.version === 3, `an append of 3 events to an empty stream returned ${show(first)}`);
    const stream = await es.load("a");
    expect(same(eventsPlain(stream.events), eventsPlain([ev(0), ev(1), ev(2)])), `after appending 3 events the stream holds ${show(eventsPlain(stream.events))}`);
    const refused = await es.append("a", 1, [ev(3), ev(4)], ids ? "k2" : undefined);
    expect(!refused.ok && !("duplicate" in refused), `an append expecting version 1 on a stream at 3 returned ${show(refused)}`);
    expect((await es.load("a")).events.length === 3, "a refused append left events in the stream");
    if (es.findCommand !== undefined) {
      expect((await es.findCommand("a", "k2")) === undefined, "a refused append recorded its command id");
      const again = await es.append("a", 3, [ev(3)], "k2");
      expect(again.ok, `after a refused append, the same command id at the right version returned ${show(again)}`);
    }
    if (es.changesSince !== undefined) {
      const n = (await es.changesSince(0)).length;
      expect(n === (ids ? 2 : 1), `changesSince lists ${n} appends; the refused one must not be listed`);
    }
  });

  await run("eventStore.conditionalAppend", "event store: an append happens only at the expected version; check and write are one step", async (set) => {
    const es = set.events;
    expect((await es.append("a", 0, [ev(0)])).ok, "an append at version 0 to an empty stream was refused");
    for (const stale of [0, 5]) {
      const r = await es.append("a", stale, [ev(1)]);
      expect(!r.ok && "actualVersion" in r && r.actualVersion === 1, `an append expecting version ${stale} on a stream at 1 returned ${show(r)}`);
    }
    expect((await es.load("a")).version === 1, "a refused append changed the stream");
    const ws = await writers(set, N);
    for (const at of [0, 1]) {
      const results = await Promise.all(ws.map((w, i) => w.events.append("c", at, [ev(i)])));
      const won = results.filter((r) => r.ok).length;
      expect(won === 1, `${N} writers appended at version ${at} at the same time: ${won} were accepted (exactly one must be)`);
      const v = (await es.load("c")).version;
      expect(v === at + 1, `after ${N} writers at version ${at} the stream is at ${v}`);
    }
  });

  await run("eventStore.versionCountsEvents", "event store: the version of a stream is the number of its events", async (set) => {
    const es = set.events;
    const empty = await es.load("a");
    expect(empty.version === 0 && empty.events.length === 0, `an unknown aggregate loads as ${show({ version: empty.version, events: empty.events.length })}`);
    let at = 0;
    const all: Event[] = [];
    for (const size of [2, 1, 3]) {
      const batch = Array.from({ length: size }, (_, i) => ev(at + i));
      const r = await es.append("a", at, batch);
      at += size;
      all.push(...batch);
      expect(r.ok && r.version === at, `after ${at} events an append returned ${show(r)}`);
    }
    const stream = await es.load("a");
    expect(stream.version === 6 && stream.events.length === 6, `6 events appended: version ${stream.version}, ${stream.events.length} events`);
    expect(same(eventsPlain(stream.events), eventsPlain(all)), "the events are not in the order they were appended");
    expect((await es.load("b")).version === 0, "appending to one aggregate changed another");
  });

  await run("eventStore.durable", "event store: what is stored is not lost", async (set) => {
    if (set.reopen === undefined) return SKIP + "the subject has no `reopen` (nothing to restart)";
    const es = set.events;
    const ids = es.findCommand !== undefined;
    await es.append("a", 0, [ev(0), ev(1)], ids ? "k1" : undefined);
    await es.append("b", 0, [ev(2)]);
    const changes = es.changesSince === undefined ? undefined : await es.changesSince(0);
    const again = (await set.reopen()).events;
    const stream = await again.load("a");
    expect(stream.version === 2 && same(eventsPlain(stream.events), eventsPlain([ev(0), ev(1)])), `after reopening, the stream holds ${show(eventsPlain(stream.events))}`);
    if (again.findCommand !== undefined && ids) {
      const found = await again.findCommand("a", "k1");
      expect(found !== undefined && same(eventsPlain(found), eventsPlain([ev(0), ev(1)])), "after reopening, the command id is not recorded");
    }
    if (again.changesSince !== undefined && changes !== undefined) expect(same(await again.changesSince(0), changes), "after reopening, changesSince lists other appends");
    expect((await again.append("a", 2, [ev(3)])).ok, "after reopening, an append at the stored version was refused");
    return undefined;
  });

  await run("eventStore.commandIds", "event store: a command id is recorded with its append; an id already recorded appends nothing", async (set) => {
    const es = set.events;
    if (es.findCommand === undefined) return SKIP + "the store has no `findCommand` (usable only for requests without a command id)";
    expect((await es.findCommand("a", "k")) === undefined, "an id never used is reported as recorded");
    expect((await es.append("a", 0, [ev(0), ev(1)], "k")).ok, "an append with a command id was refused");
    const found = await es.findCommand("a", "k");
    expect(found !== undefined && same(eventsPlain(found), eventsPlain([ev(0), ev(1)])), `findCommand returned ${show(found === undefined ? undefined : eventsPlain(found))}`);
    const before = es.changesSince === undefined ? 0 : (await es.changesSince(0)).length;
    const resent = await es.append("a", 2, [ev(2)], "k");
    expect(!resent.ok && "duplicate" in resent && same(eventsPlain(resent.events), eventsPlain([ev(0), ev(1)])), `the same command id again returned ${show(resent)}`);
    expect((await es.load("a")).version === 2, "a re-sent command id appended events");
    if (es.changesSince !== undefined) expect((await es.changesSince(0)).length === before, "a re-sent command id is listed as an append");
    expect((await es.findCommand("b", "k")) === undefined, "a command id of one aggregate is reported for another");
    expect((await es.append("b", 0, [ev(3)], "k")).ok, "the same command id on another aggregate was refused (ids are per aggregate)");
    expect((await es.append("a", 2, [ev(4)], "k2")).ok, "another command id was refused");
    return undefined;
  });

  await run("eventStore.refusals", "event store: a refusal is recorded with its command id, at the expected version only; an id recorded as refused or applied is never recorded again, and a refused id is never applied (optional; ADR-0067)", async (set) => {
    const es = set.events;
    if (es.refuse === undefined || es.isRefused === undefined) return SKIP + "the store has no `refuse` / `isRefused` (usable only for commands that do not ask to record a refusal)";
    expect((await es.append("a", 0, [ev(0)])).ok, "an append to an empty stream was refused");
    expect(!(await es.isRefused("a", "r")), "an id never used is reported as refused");
    const stale = await es.refuse("a", 0, "r");
    expect(!stale.ok && "actualVersion" in stale && stale.actualVersion === 1, `a refusal expecting version 0 on a stream at 1 returned ${show(stale)}`);
    expect(!(await es.isRefused("a", "r")), "a refusal at the wrong version was recorded");
    const first = await es.refuse("a", 1, "r");
    expect(first.ok && first.version === 1, `a refusal at the stream's version returned ${show(first)}`);
    expect(await es.isRefused("a", "r"), "a recorded refusal is not reported");
    expect((await es.load("a")).version === 1, "a refusal changed the stream");
    const again = await es.refuse("a", 1, "r");
    expect(!again.ok && "refused" in again, `the same refusal again returned ${show(again)}`);
    const applied = await es.append("a", 1, [ev(1)], "r");
    expect(!applied.ok && "refused" in applied, `an append with a refused id returned ${show(applied)}`);
    expect((await es.load("a")).version === 1, "a refused id appended events");
    expect(!(await es.isRefused("b", "r")), "a refusal of one aggregate is reported for another");
    expect((await es.append("a", 1, [ev(2)], "k")).ok, "an append with another id was refused");
    const late = await es.refuse("a", 2, "k");
    expect(!late.ok && "duplicate" in late, `a refusal of an applied id returned ${show(late)}`);
    expect(!(await es.isRefused("a", "k")), "an applied id is reported as refused");
    return undefined;
  });

  await run("eventStore.sagaIds", "event store: a saga id is recorded with its append; sagaChangesSince lists exactly the appends recorded with one, in order, with their events, the version before them and the sequence numbers of changesSince (optional; ADR-0067)", async (set) => {
    const es = set.events;
    if (es.sagaChangesSince === undefined) return SKIP + "the store has no `sagaChangesSince` (usable only for requests without a saga id)";
    expect((await es.sagaChangesSince(0)).length === 0, "an empty store lists appends with a saga id");
    expect((await es.append("a", 0, [ev(0)])).ok, "an append to an empty stream was refused");
    expect((await es.append("b", 0, [ev(1), ev(2)], undefined, "s1")).ok, "an append with a saga id was refused");
    expect(!(await es.append("b", 0, [ev(3)], undefined, "s2")).ok, "an append at the wrong version was accepted");
    expect((await es.append("a", 1, [ev(3)], "k", "s2")).ok, "an append with a command id and a saga id was refused");
    expect(!(await es.append("a", 2, [ev(4)], "k", "s3")).ok, "a re-sent command id was appended again");
    const listed = await es.sagaChangesSince(0);
    const plain = listed.map((c) => ({ aggregateId: c.aggregateId, sagaId: c.sagaId, version: c.version, events: c.events }));
    const want = [
      { aggregateId: "b", sagaId: "s1", version: 0, events: [ev(1), ev(2)] },
      { aggregateId: "a", sagaId: "s2", version: 1, events: [ev(3)] },
    ];
    expect(same(plain, want), `two accepted appends with a saga id: sagaChangesSince(0) lists ${show(plain)}`);
    if (es.changesSince !== undefined) {
      const all = await es.changesSince(0);
      const seq = (i: number): number | undefined => all[i]?.sequence;
      expect(same(listed.map((c) => c.sequence), [seq(1), seq(2)]), `the sequence numbers ${show(listed.map((c) => c.sequence))} are not those of changesSince ${show(all)}`);
    }
    const first = listed[0]?.sequence ?? 0;
    expect(same(await es.sagaChangesSince(first), listed.slice(1)), "sagaChangesSince(n) must list exactly the appends with a saga id after n");
    if (set.reopen !== undefined) {
      const again = (await set.reopen()).events;
      if (again.sagaChangesSince !== undefined) expect(same(await again.sagaChangesSince(0), listed), "after reopening, sagaChangesSince lists other appends");
    }
    return undefined;
  });

  await run("eventStore.changes", "event store: changesSince lists every append once, in order, with increasing sequence numbers", async (set) => {
    const es = set.events;
    if (es.changesSince === undefined) return SKIP + "the store has no `changesSince` (usable only without a dispatcher)";
    expect((await es.changesSince(0)).length === 0, "an empty store lists changes");
    await es.append("a", 0, [ev(0)]);
    await es.append("b", 0, [ev(1), ev(2)]);
    await es.append("a", 0, [ev(3)]);
    await es.append("a", 1, [ev(4)]);
    const all = await es.changesSince(0);
    expect(same(all.map((c) => c.aggregateId), ["a", "b", "a"]), `three accepted appends (a, b, a) and one refused: changesSince(0) lists ${show(all)}`);
    const seq = all.map((c) => c.sequence);
    expect(seq.every((s, i) => Number.isInteger(s) && s > (i === 0 ? 0 : (seq[i - 1] as number))), `the sequence numbers ${show(seq)} are not increasing integers above 0`);
    expect(same(await es.changesSince(seq[0] as number), all.slice(1)), "changesSince(n) must list exactly the appends after n");
    expect((await es.changesSince(seq[2] as number)).length === 0, "changesSince(the last sequence number) must be empty");
    return undefined;
  });

  for (const name of READ_MODELS) {
    const ms = mods[name] ?? [];
    const model = (i: number): unknown => ms[i % ms.length];
    const desc = MODEL_DESCS[name];
    const plain = (s: Snapshot | undefined): unknown => (s === undefined || desc === undefined ? undefined : { position: s.position, model: toPlain(desc, s.model) });
    const store = (set: StoreSet): AnyReadModelStore => storeOf(set.readModels as Stores, name);

    const none = (st: Stored, g: number): boolean => st.generation === g && st.snapshot === undefined;

    await run(`readModelStore.${name}.conditionalSave`, "read model store: a save happens only at the expected position; the model and its position are stored together", async (set) => {
      if (ms.length === 0) throw new Mismatch("the traces hold no read model to store");
      const s = store(set);
      expect(none(await s.load("a"), 0), `an unknown aggregate loads as ${show(await s.load("a"))} (generation 0 and no snapshot are expected)`);
      expect(!(await s.save("a", 0, 1, { model: model(0), position: 2 })), "a save expecting position 1 on an empty store was accepted");
      expect(none(await s.load("a"), 0), "a refused save stored something");
      expect(await s.save("a", 0, 0, { model: model(0), position: 1 }), "a save expecting position 0 on an empty store was refused");
      expect(same(plain((await s.load("a")).snapshot), plain({ model: model(0), position: 1 })), "the stored snapshot is not the one saved");
      for (const stale of [0, 2]) {
        expect(!(await s.save("a", 0, stale, { model: model(1), position: 5 })), `a save expecting position ${stale} on a read model at 1 was accepted`);
      }
      expect(same(plain((await s.load("a")).snapshot), plain({ model: model(0), position: 1 })), "a refused save changed the stored snapshot");
      expect(await s.save("a", 0, 1, { model: model(1), position: 3 }), "a save at the stored position was refused");
      expect(same(plain((await s.load("a")).snapshot), plain({ model: model(1), position: 3 })), "the stored snapshot is not the one saved last");
      expect((await s.load("a")).generation === 0, "saving changed the generation");
      expect(none(await s.load("b"), 0), "saving for one aggregate changed another");
      const ws = await writers(set, N);
      const results = await Promise.all(ws.map((w, i) => store(w).save("c", 0, 0, { model: model(i), position: i + 1 })));
      const winners = results.flatMap((ok, i) => (ok ? [i] : []));
      expect(winners.length === 1, `${N} writers saved at position 0 at the same time: ${winners.length} were accepted (exactly one must be)`);
      const w = winners[0] as number;
      expect(same(plain((await s.load("c")).snapshot), plain({ model: model(w), position: w + 1 })), "the stored snapshot is not the accepted writer's model with its position");
    });

    await run(`readModelStore.${name}.durable`, "read model store: a saved snapshot is found again", async (set) => {
      if (set.reopen === undefined) return SKIP + "the subject has no `reopen` (nothing to restart)";
      if (ms.length === 0) throw new Mismatch("the traces hold no read model to store");
      await store(set).save("a", 0, 0, { model: model(0), position: 4 });
      const again = store(await set.reopen());
      expect(same(plain((await again.load("a")).snapshot), plain({ model: model(0), position: 4 })), "after reopening, the snapshot is not the one saved");
      expect(await again.save("a", 0, 4, { model: model(1), position: 5 }), "after reopening, a save at the stored position was refused");
      return undefined;
    });

    await run(`readModelStore.${name}.discard`, "read model store: discard removes the read model of one aggregate, whatever it is (to rebuild it)", async (set) => {
      const s = store(set);
      if (s.discard === undefined) return SKIP + "the store has no `discard` (its read models cannot be rebuilt)";
      if (ms.length === 0) throw new Mismatch("the traces hold no read model to store");
      await s.discard("a");
      expect((await s.load("a")).snapshot === undefined, "discarding nothing stored something");
      const g = (await s.load("a")).generation;
      await s.save("a", g, 0, { model: model(0), position: 7 });
      await s.save("b", 0, 0, { model: model(1), position: 2 });
      await s.discard("a");
      const after = await s.load("a");
      expect(after.snapshot === undefined, "after discard a snapshot is still stored");
      expect(same(plain((await s.load("b")).snapshot), plain({ model: model(1), position: 2 })), "discarding one aggregate changed another");
      expect(!(await s.save("a", after.generation, 7, { model: model(1), position: 8 })), "after discard a save at the old position was accepted");
      expect(await s.save("a", after.generation, 0, { model: model(1), position: 1 }), "after discard a save at position 0 (in the generation read after it) was refused");
      return undefined;
    });

    await run(`readModelStore.${name}.generation`, "read model store: a save is accepted only in the generation read; discard starts a new generation, and the generation never goes back", async (set) => {
      if (ms.length === 0) throw new Mismatch("the traces hold no read model to store");
      const s = store(set);
      expect(none(await s.load("a"), 0), `an unknown aggregate loads as ${show(await s.load("a"))} (generation 0 and no snapshot are expected)`);
      expect(!(await s.save("a", 1, 0, { model: model(0), position: 3 })), "a save expecting generation 1 on a read model in generation 0 was accepted");
      expect(await s.save("a", 0, 0, { model: model(0), position: 3 }), "a save in generation 0 at position 0 on an empty store was refused");
      if (s.discard === undefined) return SKIP + "the store has no `discard` (it is always in generation 0)";
      // what a process read before a rebuild
      const held = await s.load("a");
      await s.discard("a");
      expect(none(await s.load("a"), 1), `after one discard the store answers ${show(await s.load("a"))} (generation 1 and no snapshot are expected)`);
      // the rebuild leaves the read model at the position it had
      expect(await s.save("a", 1, 0, { model: model(1), position: 3 }), "a save in the generation read after the discard was refused");
      expect(
        !(await s.save("a", held.generation, held.snapshot?.position ?? 0, { model: model(0), position: 4 })),
        "a save from a snapshot read before the discard was accepted (its position fits; the generation must be compared too)",
      );
      expect(same(plain((await s.load("a")).snapshot), plain({ model: model(1), position: 3 })), "a save refused for its generation changed the stored snapshot");
      expect(await s.save("a", 1, 3, { model: model(0), position: 4 }), "a save at the stored generation and position was refused");
      expect((await s.load("a")).generation === 1, "saving changed the generation");
      await s.discard("a");
      await s.discard("a");
      expect(none(await s.load("a"), 3), `after three discards the store answers ${show(await s.load("a"))} (generation 3 and no snapshot are expected)`);
      await s.discard("d");
      expect(none(await s.load("d"), 1), "discarding an aggregate nothing was stored for did not start a generation");
      expect((await s.load("b")).generation === 0, "discarding one aggregate changed the generation of another");
      for (const old of [0, 1, 2]) {
        expect(!(await s.save("a", old, 0, { model: model(0), position: 1 })), `in generation 3 a save expecting generation ${old} was accepted`);
      }
      if (set.reopen !== undefined) {
        const again = store(await set.reopen());
        expect(none(await again.load("a"), 3), "after reopening, the generation is not the one stored");
        expect(!(await again.save("a", 2, 0, { model: model(0), position: 1 })), "after reopening, a save from an earlier generation was accepted");
        expect(await again.save("a", 3, 0, { model: model(0), position: 1 }), "after reopening, a save in the stored generation was refused");
      }
      return undefined;
    });
  }
  if (READ_MODELS.length > 0) {
    checks.push({
      id: "readModelStore.damageDetected",
      requirement: "read model store: a damaged read model (a torn save) is detected and rebuilt",
      status: "skipped",
      detail: "cannot be checked from outside the store: only the adapter knows how its storage is damaged",
    });
  }

  await run("checkpointStore.roundTrip", "checkpoint store: a saved checkpoint is found again, per name", async (set) => {
    const cs = set.checkpoints;
    if (cs === undefined) return SKIP + "the subject has no `checkpoints`";
    expect((await cs.load("x")) === 0, "an unknown name does not load as 0");
    await cs.save("x", 5);
    expect((await cs.load("x")) === 5, "the checkpoint loaded is not the one saved");
    await cs.save("x", 7);
    expect((await cs.load("x")) === 7 && (await cs.load("y")) === 0, "checkpoints are not kept per name");
    if (set.reopen !== undefined) {
      const again = (await set.reopen()).checkpoints;
      expect(again !== undefined && (await again.load("x")) === 7, "after reopening, the checkpoint is lost");
    }
    return undefined;
  });
}

/** Only the check of the event schema fingerprints (ADR-0062; also part of
`checkAdapters`), without the traces. */
export async function checkEventSchemaFingerprints(subject: Subject = inMemory): Promise<Check> {
  const checks: Check[] = [];
  await fingerprintCheck(subject, checks);
  return checks[0]!;
}

/** ADR-0062 (optional): the event schema fingerprints of the storage. Starts
from the layer's own (which the storage may have recorded when opened). */
async function fingerprintCheck(subject: Subject, checks: Check[]): Promise<void> {
  const id = "eventSchemas.fingerprints";
  const requirement = "event schemas: the storage records the fingerprints of the event schemas and refuses a layer whose schemas differ (optional; ADR-0062)";
  let set: StoreSet | undefined;
  try {
    set = await open(subject);
    const check = set.checkEventSchemas?.bind(set);
    if (check === undefined) {
      checks.push({ id, requirement, status: "skipped", detail: "the subject has no `checkEventSchemas` (optional)" });
    } else {
      type F = { readonly version: number; readonly type: string; readonly sha256: string };
      const own: ReadonlyArray<F> = app.EVENT_SCHEMA_FINGERPRINTS;
      const later: F = { version: own.length + 1, type: "Later", sha256: "1".repeat(64) };
      const accepts = async (fs: ReadonlyArray<F>, what: string): Promise<void> => {
        try {
          await check(fs);
        } catch (e) {
          throw new Mismatch(`${what}: refused (${text(e)})`);
        }
      };
      const refuses = async (fs: ReadonlyArray<F>, what: string, on: (fs: ReadonlyArray<F>) => Promise<void> | void = check): Promise<void> => {
        let refused = false;
        try {
          await on(fs);
        } catch {
          refused = true;
        }
        expect(refused, what);
      };
      await accepts(own, "the layer's own event schemas");
      await accepts(own, "the layer's own event schemas, again");
      if (own.length > 0) {
        await refuses([{ ...own[0]!, sha256: "2".repeat(64) }, ...own.slice(1)], "version 1 with another fingerprint was accepted");
        await accepts(own, "the layer's own event schemas after a refused fingerprint (was it recorded?)");
      }
      await accepts([...own, later], "a later version (a layer of a later schema)");
      await refuses(own, "a storage with a version the layer does not know recorded was accepted");
      await refuses([...own, { ...later, sha256: "3".repeat(64) }], "the later version with another fingerprint was accepted");
      if (set.reopen !== undefined) {
        // the storage may refuse the reopening itself (the generated SQLite
        // stores check the layer's own fingerprints when opened): it kept them
        let again: StoreSet | undefined;
        try {
          again = await set.reopen();
        } catch {
          again = undefined;
        }
        if (again !== undefined) {
          const checkAgain = again.checkEventSchemas?.bind(again);
          if (checkAgain !== undefined) await refuses(own, "after reopening, the recorded fingerprints are lost", checkAgain);
          if (again.close !== undefined) await again.close();
        }
      }
      checks.push({ id, requirement, status: "passed", detail: "" });
    }
  } catch (e) {
    checks.push({ id, requirement, status: "failed", detail: e instanceof Mismatch ? e.message : `threw: ${text(e)}` });
  }
  try {
    if (set?.close !== undefined) await set.close();
  } catch {
    // closing is not what is checked
  }
}

/** Only the check of the event schema of the events stored without one
(ADR-0065; also part of `checkAdapters`), without the traces. */
export async function checkLegacyEventSchema(subject: Subject = inMemory): Promise<Check> {
  const checks: Check[] = [];
  await legacyCheck(subject, checks);
  return checks[0]!;
}

/** ADR-0065 (optional): the event schema of the events stored without one.
On a new storage with the layer's own fingerprints: 1 when the layer knows
schema 1 only, else 0 (no such events), and nothing for a domain declaring no
event schemas; the same schema declared is accepted; another one is refused,
changing nothing; reopened, the storage still has it. */
async function legacyCheck(subject: Subject, checks: Check[]): Promise<void> {
  const id = "eventSchemas.legacy";
  const requirement = "event schemas: the storage records the event schema of the events stored without one and refuses another one declared (optional; ADR-0065)";
  let set: StoreSet | undefined;
  try {
    set = await open(subject);
    const decide = set.legacyEventSchema?.bind(set);
    if (decide === undefined) {
      checks.push({ id, requirement, status: "skipped", detail: "the subject has no `legacyEventSchema` (optional)" });
    } else {
      const own = app.EVENT_SCHEMA_FINGERPRINTS;
      const first = await decide(own);
      if (own.length === 0) {
        expect(first === undefined, `a domain declaring no event schemas got the schema ${String(first)} for the events stored without one`);
      } else {
        const want = own.length === 1 ? 1 : 0;
        expect(first === want, `a new storage: the schema of the events stored without one is ${String(first)}, want ${want}`);
        expect((await decide(own, want === 0 ? undefined : want)) === want, "the schema recorded, declared again, is not accepted as it is");
        let refused = false;
        try {
          await decide(own, want === 1 ? 2 : 1);
        } catch {
          refused = true;
        }
        expect(refused, "a declaration other than the schema recorded was accepted");
        expect((await decide(own)) === want, "after a refused declaration, the schema recorded changed");
        if (set.reopen !== undefined) {
          const again = await set.reopen();
          const decideAgain = again.legacyEventSchema?.bind(again);
          if (decideAgain !== undefined) expect((await decideAgain(own)) === want, "after reopening, the schema recorded is lost");
          if (again.close !== undefined) await again.close();
        }
      }
      checks.push({ id, requirement, status: "passed", detail: "" });
    }
  } catch (e) {
    checks.push({ id, requirement, status: "failed", detail: e instanceof Mismatch ? e.message : `threw: ${text(e)}` });
  }
  try {
    if (set?.close !== undefined) await set.close();
  } catch {
    // closing is not what is checked
  }
}

/** The generated layers on the stores under test, where a trace cannot go:
a store without command ids, and a dispatcher whose read model store fails. */
async function layerChecks(fx: Fixtures, subject: Subject, checks: Check[]): Promise<void> {
  const first = fx.traces.flatMap((t) => t.steps).find((s) => s.op === "command" && s.outcome === "accepted");
  const request = (a: string): { [field: string]: unknown } => ({ ...first?.request, [fx.idField]: a });
  const useCase = first?.useCase ?? "";
  const attempt = async (id: string, requirement: string, body: (set: StoreSet) => Promise<string[] | string>): Promise<void> => {
    try {
      if (first === undefined) throw new Mismatch("the traces accept no command");
      const set = await open(subject);
      const r = await body(set);
      if (set.close !== undefined) await set.close();
      if (typeof r === "string") checks.push({ id, requirement, status: "skipped", detail: r });
      else checks.push({ id, requirement, status: r.length === 0 ? "passed" : "failed", detail: r.join("; ") });
    } catch (e) {
      checks.push({ id, requirement, status: "failed", detail: e instanceof Mismatch ? e.message : `threw: ${text(e)}` });
    }
  };

  await attempt("layers.commandIdNeedsSupport", "a use case given a command id refuses a store that cannot record command ids", async (set) => {
    const real = set.events;
    const old: EventStore<Event> = { load: (a) => real.load(a), append: (a, v, e) => real.append(a, v, e) };
    const controller = wiring.controller(old, set.readModels, "sync");
    let refused = false;
    try {
      await controller.dispatch(useCase, { ...request("a"), [fx.commandIdField]: "k" });
    } catch {
      refused = true;
    }
    const plain = await controller.dispatch(useCase, request("a"));
    const problems: string[] = [];
    if (!refused) problems.push("a request with a command id ran on a store without findCommand");
    if (plain.status !== "accepted" || (await real.load("a")).version === 0) problems.push(`a request without a command id returned ${show(plain)}`);
    return problems;
  });

  if (READ_MODELS.length === 0) return;
  await attempt("layers.dispatcher", "a dispatcher brings the read models up to date and does not move its checkpoint past an aggregate it could not catch up", async (set) => {
    const real = set.events;
    const stores = set.readModels as Stores;
    if (real.changesSince === undefined) return "the store has no `changesSince`";
    let blocked = false;
    const guarded = asStores(
      Object.fromEntries(
        READ_MODELS.map((name): [string, AnyReadModelStore] => [
          name,
          {
            load: (a) => storeOf(stores, name).load(a),
            save: async (a, generation, expected, snapshot) => {
              if (blocked && a === "b") throw new Error("read model store is down for b");
              return storeOf(stores, name).save(a, generation, expected, snapshot);
            },
          },
        ]),
      ),
    );
    const checkpoints = set.checkpoints ?? wiring.inMemoryCheckpoints();
    const controller = wiring.controller(real, stores, "deferred");
    const d = wiring.dispatcher(real, guarded, checkpoints);
    if (d === undefined || checkpoints === undefined) return "the layout has no dispatcher";
    const position = async (a: string): Promise<number> => Math.min(...(await Promise.all(READ_MODELS.map(async (name) => (await storeOf(stores, name).load(a)).snapshot?.position ?? 0))));
    const problems: string[] = [];
    for (const a of ["a", "b"]) {
      const vm = await controller.dispatch(useCase, request(a));
      if (vm.status !== "accepted" || (vm as { readModelsCurrent?: unknown }).readModelsCurrent !== false) problems.push(`deferred command on ${a}: ${show(vm)}`);
    }
    const lenA = (await real.load("a")).version;
    const lenB = (await real.load("b")).version;
    const seq = (await real.changesSince(0)).map((c) => c.sequence);
    if (seq.length !== 2) return [...problems, `two appends are listed as ${show(seq)}`];
    if ((await position("a")) !== 0 || (await position("b")) !== 0) problems.push("a deferred command updated a read model");
    blocked = true;
    const r1 = await d.runOnce();
    if (r1.changes !== 2 || r1.checkpoint !== seq[0] || r1.current !== false) problems.push(`round with b blocked: ${show(r1)}`);
    if ((await position("a")) !== lenA || (await position("b")) !== 0) problems.push("after the blocked round: a must be current, b untouched");
    if ((await checkpoints.load("read-models")) !== seq[0]) problems.push("the checkpoint moved past a change that was not applied");
    blocked = false;
    const r2 = await d.runOnce();
    if (r2.changes !== 1 || r2.checkpoint !== seq[1] || r2.current !== true) problems.push(`round after b recovered: ${show(r2)}`);
    if ((await position("b")) !== lenB) problems.push("b was not brought up to date");
    const r3 = await d.runOnce();
    if (r3.changes !== 0 || r3.checkpoint !== seq[1] || r3.current !== true) problems.push(`idle round: ${show(r3)}`);
    let refused = false;
    try {
      const without: EventStore<Event> = { load: (a) => real.load(a), append: (a, v, e) => real.append(a, v, e) };
      await wiring.dispatcher(without, stores, wiring.inMemoryCheckpoints())?.runOnce();
    } catch {
      refused = true;
    }
    if (!refused) problems.push("a store without changesSince was accepted");
    return problems;
  });

  await attempt("layers.rebuild", "rebuilding gives back the projection of the stream, whatever was stored, and what was read before it is not saved after it", async (set) => {
    const real = set.events;
    const stores = set.readModels as Stores;
    if (real.changesSince === undefined) return "the store has no `changesSince`";
    if (READ_MODELS.some((name) => storeOf(stores, name).discard === undefined)) return "a read model store has no `discard`";
    const controller = wiring.controller(real, stores, "sync");
    const projector = wiring.projector(real, stores);
    if (projector === undefined) return "the layout has no projector";
    const problems: string[] = [];
    const plainOf = async (a: string): Promise<unknown> => Promise.all(READ_MODELS.map(async (name) => {
      const snapshot = (await storeOf(stores, name).load(a)).snapshot;
      const desc = MODEL_DESCS[name];
      return snapshot === undefined || desc === undefined ? undefined : { position: snapshot.position, model: toPlain(desc, snapshot.model) };
    }));
    for (const a of ["a", "b"]) await controller.dispatch(useCase, request(a));
    const sound = { a: await plainOf("a"), b: await plainOf("b") };
    // damage: another model, at the position of the end of the stream (catching
    // up finds nothing to do), in the generation the read model is in
    const others = samples(fx).models;
    for (const a of ["a", "b"]) {
      const version = (await real.load(a)).version;
      for (const name of READ_MODELS) {
        const desc = MODEL_DESCS[name];
        const now = await storeOf(stores, name).load(a);
        const stored = now.snapshot;
        if (desc === undefined || stored === undefined) throw new Mismatch(`no read model ${name} after a command`);
        const wrong = (others[name] ?? []).find((m) => !same(toPlain(desc, m), toPlain(desc, stored.model)));
        await storeOf(stores, name).save(a, now.generation, stored.position, { model: wrong ?? stored.model, position: wrong === undefined ? version + 2 : version });
      }
    }
    // what a process holds that read the damaged read models of a
    const held = await Promise.all(READ_MODELS.map((name) => storeOf(stores, name).load("a")));
    if (!(await projector.project("a", -1, []))) problems.push("catching up reported a damaged read model as not current");
    if (same(await plainOf("a"), sound.a)) problems.push("the damage was not stored (nothing to rebuild)");
    const one = await projector.rebuild("a");
    if (!one || !same(await plainOf("a"), sound.a)) problems.push(`after rebuilding a: ${show(await plainOf("a"))}, the projection is ${show(sound.a)}`);
    // ADR-0059: that process saves what it holds; nothing of it may be stored
    for (let i = 0; i < READ_MODELS.length; i++) {
      const h = held[i];
      const name = READ_MODELS[i];
      if (h === undefined || name === undefined || h.snapshot === undefined) continue;
      if (await storeOf(stores, name).save("a", h.generation, h.snapshot.position, { model: h.snapshot.model, position: h.snapshot.position + 1 })) {
        problems.push(`after rebuilding a, a save from a snapshot of ${name} read before the rebuild was accepted`);
      }
    }
    if (!same(await plainOf("a"), sound.a)) problems.push("after rebuilding a, a save from before the rebuild changed the read models");
    if (same(await plainOf("b"), sound.b)) problems.push("rebuilding a changed b");
    const all = await projector.rebuildAll();
    if (all.aggregates !== 2 || !all.current) problems.push(`rebuildAll returned ${show(all)}`);
    if (!same(await plainOf("a"), sound.a) || !same(await plainOf("b"), sound.b)) problems.push("after rebuildAll the read models are not the projections");
    let refused = false;
    try {
      const without = asStores(Object.fromEntries(READ_MODELS.map((name): [string, AnyReadModelStore] => [name, { load: (a) => storeOf(stores, name).load(a), save: (a, g, e, sn) => storeOf(stores, name).save(a, g, e, sn) }])));
      await wiring.projector(real, without)?.rebuild("a");
    } catch {
      refused = true;
    }
    if (!refused) problems.push("a read model store without discard was accepted");
    return problems;
  });
}

/** Checks the stores a `subject` makes against the runtime model: replays
the traces of `domainc testgen --runtime` (the parsed
`<stem>.runtime.fixtures.json`) on the generated layers over those stores,
then checks the requirements on adapters one by one. This is a test, not a
proof: the traces are samples, and what happens when a process stops in the
middle of a write cannot be seen from here. */
export async function checkAdapters(fixtures: unknown, subject: Subject = inMemory): Promise<Report> {
  const fx = fixtures as Fixtures;
  if (fx === null || typeof fx !== "object" || fx.kind !== "runtime" || !Array.isArray(fx.traces)) {
    throw new Error("checkAdapters: the fixtures are not runtime traces (domainc testgen --runtime)");
  }
  if (fx.entry !== ENTRY) throw new Error(`checkAdapters: the traces are of ${fx.entry}, this layout is of ${ENTRY}`);
  if (!same([...fx.readModels].sort(), [...READ_MODELS].sort())) throw new Error("checkAdapters: the traces and this layout have different read models (generate both again)");
  const tally = new Tally();
  const checks: Check[] = [];
  const probe = await open(subject);
  const missing = [
    ...(probe.events.findCommand === undefined ? ["findCommand"] : []),
    ...(READ_MODELS.length > 0 && probe.events.changesSince === undefined ? ["changesSince"] : []),
  ];
  const stores = probe.readModels;
  const noDiscard = stores !== undefined && READ_MODELS.some((name) => storeOf(stores, name).discard === undefined);
  if (probe.close !== undefined) await probe.close();
  const requirement = "the generated layers over these stores do what the runtime model does, step by step";
  if (missing.length > 0 || noDiscard) {
    const what = [...(missing.length > 0 ? [`${missing.join(" and ")} of the event store`] : []), ...(noDiscard ? ["discard of the read model stores"] : [])];
    checks.push({ id: "traces", requirement, status: "failed", detail: `not run: the traces need ${what.join(" and ")}` });
  } else {
    await replay(fx, subject, tally);
    checks.push({ id: "traces", requirement, status: tally.failures === 0 ? "passed" : "failed", detail: tally.failures === 0 ? "" : `${tally.failures} differences` });
  }
  await directChecks(fx, subject, checks);
  await layerChecks(fx, subject, checks);
  await fingerprintCheck(subject, checks);
  await legacyCheck(subject, checks);
  for (const c of checks) if (c.status === "failed" && c.id !== "traces") tally.note(`${c.id}: ${c.detail}`);
  return {
    ok: checks.every((c) => c.status !== "failed"),
    traces: fx.traces.length,
    steps: tally.steps,
    failures: tally.failures,
    outcomes: tally.outcomes,
    checks,
    messages: tally.messages,
  };
}
