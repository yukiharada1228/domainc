// Runs a scenario against a compiled clean-architecture output (ADR-0047):
// every step goes through the controller, as a transport would call it.
// Prints the view models as canonical JSON (sorted keys), one per line.
//
// usage: cleanarch_runner.mjs <dir of the compiled output> <scenario.json>
// A step is { "useCase", "request" }; with "stale": true the use case reads
// the stream as it was before its last event (another writer got in first).
// "failProjection" / "contendProjection": see below. A step { "sagaChanges": true }
// prints the appends recorded with a saga id (ADR-0067).
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { join } from "node:path";

const [dir, scenarioPath] = process.argv.slice(2);
const { createController } = await import(pathToFileURL(join(dir, "main.js")).href);
const { InMemoryEventStore } = await import(pathToFileURL(join(dir, "adapters", "gateways", "in_memory_event_store.js")).href);

class Store {
  constructor() {
    this.inner = new InMemoryEventStore();
    this.stale = false;
  }
  async load(id) {
    const s = await this.inner.load(id);
    if (!this.stale || s.events.length === 0) return s;
    return { events: s.events.slice(0, -1), version: s.version - 1 };
  }
  append(id, expected, events, commandId, sagaId) {
    return this.inner.append(id, expected, events, commandId, sagaId);
  }
  findCommand(id, commandId) {
    return this.inner.findCommand(id, commandId);
  }
  // ADR-0067: recording refusals (commands a saga sends)
  refuse(id, expected, commandId) {
    return this.inner.refuse(id, expected, commandId);
  }
  isRefused(id, commandId) {
    return this.inner.isRefused(id, commandId);
  }
  // ADR-0067 stage 3c: saga ids recorded with appends
  sagaChangesSince(sequence) {
    return this.inner.sagaChangesSince(sequence);
  }
}

function canonical(v) {
  if (Array.isArray(v)) return v.map(canonical);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])]));
  return v;
}

// ADR-0048: with "failProjection": true saving a read model throws during
// this step; with "contendProjection": true the first save of the step is
// refused as if another writer had got in first (the projector must retry).
const main = await import(pathToFileURL(join(dir, "main.js")).href);
let failProjection = false;
let contend = false;
function faulty(inner) {
  return {
    load: (id) => inner.load(id),
    save: async (id, generation, expected, snapshot) => {
      if (failProjection) throw new Error("read model store is down");
      if (contend) {
        contend = false;
        return false;
      }
      return inner.save(id, generation, expected, snapshot);
    },
  };
}

const store = new Store();
const readModels = main.inMemoryReadModels
  ? Object.fromEntries(Object.entries(main.inMemoryReadModels()).map(([name, s]) => [name, faulty(s)]))
  : undefined;
const controller = readModels ? createController(store, readModels) : createController(store);
if (readModels) {
  // the in-memory read model store refuses a save from a stale position
  const { InMemoryReadModelStore } = await import(pathToFileURL(join(dir, "adapters", "gateways", "in_memory_read_model_store.js")).href);
  const rm = new InMemoryReadModelStore();
  // (all in generation 0: nothing is discarded here; ADR-0059)
  const first = await rm.save("a", 0, 0, { model: "m1", position: 2 });
  const stale = await rm.save("a", 0, 0, { model: "old", position: 1 });
  const next = await rm.save("a", 0, 2, { model: "m2", position: 3 });
  console.log(JSON.stringify({ check: "readModelStore", first, next, stale, stored: (await rm.load("a")).snapshot.model }));
}
for (const step of JSON.parse(readFileSync(scenarioPath, "utf8"))) {
  // ADR-0067 stage 3c: { "sagaChanges": true } lists the appends recorded with a saga id
  if (step.sagaChanges === true) {
    const changes = (await store.sagaChangesSince(0)).map((c) => ({ aggregateId: c.aggregateId, events: c.events.length, sagaId: c.sagaId, sequence: c.sequence, version: c.version }));
    console.log(JSON.stringify(canonical({ sagaChanges: changes })));
    continue;
  }
  store.stale = step.stale === true;
  failProjection = step.failProjection === true;
  contend = step.contendProjection === true;
  const vm = await controller.dispatch(step.useCase, step.request);
  console.log(JSON.stringify(canonical(vm)));
}
