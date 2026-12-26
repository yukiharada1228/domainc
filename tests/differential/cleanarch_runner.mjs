// Runs a scenario against a compiled clean-architecture output (ADR-0046):
// every step goes through the controller, as a transport would call it.
// Prints the view models as canonical JSON (sorted keys), one per line.
//
// usage: cleanarch_runner.mjs <dir of the compiled output> <scenario.json>
// A step is { "useCase", "request" }; with "stale": true the use case reads
// the stream as it was before its last event (another writer got in first).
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
  append(id, expected, events) {
    return this.inner.append(id, expected, events);
  }
}

function canonical(v) {
  if (Array.isArray(v)) return v.map(canonical);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])]));
  return v;
}

const store = new Store();
const controller = createController(store);
for (const step of JSON.parse(readFileSync(scenarioPath, "utf8"))) {
  store.stale = step.stale === true;
  const vm = await controller.dispatch(step.useCase, step.request);
  console.log(JSON.stringify(canonical(vm)));
}
