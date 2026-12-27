// Adapters that break one requirement each (ADR-0056): the conformance kit
// must fail the check of that requirement. Every mutant wraps the layout's
// in-memory stores and changes one thing. `sound*` subjects break nothing.
//
// subjects(kit) -> { name: Subject }
const tick = () => new Promise((r) => setTimeout(r, 1));

/** A read model store of its own (the in-memory one cannot be made to misbehave from outside). */
class MapStore {
  constructor(kind) {
    this.kind = kind;
    this.snapshots = new Map();
    this.generations = new Map();
  }
  async load(a) {
    return { generation: this.generations.get(a) ?? 0, snapshot: this.snapshots.get(a) };
  }
  async save(a, generation, expected, snapshot) {
    const position = () => this.snapshots.get(a)?.position ?? 0;
    if (this.kind === "unconditionalSave") {
      this.snapshots.set(a, snapshot);
      return true;
    }
    // the generation read is not compared: what was read before a rebuild is saved after it
    if (this.kind !== "ignoresGeneration" && (this.generations.get(a) ?? 0) !== generation) return false;
    if (position() !== expected) return false;
    // the check and the write are apart: another writer gets in between
    if (this.kind === "racySave") await tick();
    // the model is stored, the position is counted separately
    this.snapshots.set(a, this.kind === "positionApart" ? { model: snapshot.model, position: expected + 1 } : snapshot);
    return true;
  }
  async discard(a) {
    const had = this.snapshots.has(a);
    // a discard that leaves the snapshot: a rebuild then starts from the damage
    if (this.kind !== "discardKeepsSnapshot") this.snapshots.delete(a);
    // a discard that starts no generation
    if (this.kind === "discardKeepsGeneration") return;
    // the generation is kept with the snapshot: none without one
    if (this.kind === "noGenerationWithoutSnapshot" && !had) return;
    this.generations.set(a, (this.generations.get(a) ?? 0) + 1);
  }
}

export function subjects(kit) {
  const names = (set) => (set.readModels === undefined ? [] : Object.keys(set.readModels));
  const withEvents = (make) => async () => {
    const set = await kit.inMemory();
    return { ...set, events: make(set.events) };
  };
  const withModels = (kind) => async () => {
    const set = await kit.inMemory();
    return { ...set, readModels: Object.fromEntries(names(set).map((n) => [n, new MapStore(kind)])) };
  };
  const full = (inner, over) => ({
    load: (a) => inner.load(a),
    append: (a, v, e, c) => inner.append(a, v, e, c),
    findCommand: (a, c) => inner.findCommand(a, c),
    changesSince: (s) => inner.changesSince(s),
    ...over,
  });
  return {
    // --- nothing broken
    sound: kit.inMemory,
    // the same storage "opened again": the durability checks run and pass
    soundReopen: async () => {
      const set = await kit.inMemory();
      const again = { ...set, reopen: async () => again };
      return again;
    },
    // --- event store: all or nothing
    // a refused append still records its command id
    tornCommandId: withEvents((inner) => {
      const torn = new Map();
      return full(inner, {
        append: async (a, v, e, c) => {
          if (c !== undefined && torn.has(a + "/" + c)) return { ok: false, duplicate: true, events: torn.get(a + "/" + c) };
          const r = await inner.append(a, v, e, c);
          if (!r.ok && !("duplicate" in r) && c !== undefined) torn.set(a + "/" + c, []);
          return r;
        },
        findCommand: async (a, c) => torn.get(a + "/" + c) ?? inner.findCommand(a, c),
      });
    }),
    // a refused append leaves its first event behind
    tornAppend: withEvents((inner) =>
      full(inner, {
        append: async (a, v, e, c) => {
          const r = await inner.append(a, v, e, c);
          if (!r.ok && !("duplicate" in r)) await inner.append(a, r.actualVersion, e.slice(0, 1));
          return r;
        },
      }),
    ),
    // --- event store: check and write are one step
    racyAppend: withEvents((inner) =>
      full(inner, {
        append: async (a, v, e, c) => {
          const seen = (await inner.load(a)).version;
          await tick();
          if (seen !== v) return { ok: false, actualVersion: seen };
          return inner.append(a, (await inner.load(a)).version, e, c);
        },
      }),
    ),
    // --- event store: the version is the number of events
    versionCountsAppends: withEvents((inner) => {
      const appends = new Map();
      const count = (a) => appends.get(a) ?? 0;
      return full(inner, {
        load: async (a) => ({ events: (await inner.load(a)).events, version: count(a) }),
        append: async (a, v, e, c) => {
          if (c !== undefined && (await inner.findCommand(a, c)) !== undefined) return inner.append(a, v, e, c);
          if (v !== count(a)) return { ok: false, actualVersion: count(a) };
          const r = await inner.append(a, (await inner.load(a)).version, e, c);
          if (!r.ok) return r;
          appends.set(a, count(a) + 1);
          return { ok: true, version: count(a) };
        },
      });
    }),
    // --- event store: what is stored is not lost
    forgetsOnReopen: async () => ({ ...(await kit.inMemory()), reopen: async () => kit.inMemory() }),
    // --- event store: command ids
    forgetsCommandIds: withEvents((inner) => full(inner, { append: (a, v, e) => inner.append(a, v, e), findCommand: async () => undefined })),
    commandIdsAcrossAggregates: withEvents((inner) => {
      const all = new Map();
      return full(inner, {
        append: async (a, v, e, c) => {
          if (c !== undefined && all.has(c)) return { ok: false, duplicate: true, events: all.get(c) };
          const r = await inner.append(a, v, e);
          if (r.ok && c !== undefined) all.set(c, [...e]);
          return r;
        },
        findCommand: async (_a, c) => all.get(c),
      });
    }),
    // --- event store: the list of changes
    listsRefusedAppends: withEvents((inner) => {
      const log = [];
      return full(inner, {
        append: async (a, v, e, c) => {
          const r = await inner.append(a, v, e, c);
          if (!("duplicate" in r)) log.push(a);
          return r;
        },
        changesSince: async (s) => log.slice(Math.max(0, s)).map((aggregateId, i) => ({ sequence: Math.max(0, s) + i + 1, aggregateId })),
      });
    }),
    changesNotAfter: withEvents((inner) => full(inner, { changesSince: async (s) => inner.changesSince(Math.max(0, s - 1)) })),
    // --- read model store
    unconditionalSave: withModels("unconditionalSave"),
    racySave: withModels("racySave"),
    positionApart: withModels("positionApart"),
    discardKeepsSnapshot: withModels("discardKeepsSnapshot"),
    // a store that cannot discard cannot run the traces (they rebuild): said, not skipped
    withoutDiscard: async () => {
      const set = await withModels("sound")();
      return { ...set, readModels: Object.fromEntries(Object.entries(set.readModels ?? {}).map(([n, st]) => [n, { load: (a) => st.load(a), save: (a, g, e, sn) => st.save(a, g, e, sn) }])) };
    },
    // --- read model store: generations (ADR-0059)
    ignoresGeneration: withModels("ignoresGeneration"),
    discardKeepsGeneration: withModels("discardKeepsGeneration"),
    noGenerationWithoutSnapshot: withModels("noGenerationWithoutSnapshot"),
    // --- checkpoint store
    oneCheckpointForAll: async () => {
      const set = await kit.inMemory();
      if (set.checkpoints === undefined) return set;
      const cs = set.checkpoints;
      return { ...set, checkpoints: { load: () => cs.load("x"), save: (_n, s) => cs.save("x", s) } };
    },
    // --- stores that lack what the traces need
    withoutCommandIds: withEvents((inner) => ({ load: (a) => inner.load(a), append: (a, v, e) => inner.append(a, v, e), changesSince: (s) => inner.changesSince(s) })),
  };
}
