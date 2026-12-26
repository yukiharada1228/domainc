// Compares a compiled clean-architecture output with the runtime model
// (ADR-0050). The fixtures are traces of DomainC.Runtime.exec, the model
// proved in Lean, run on the IR evaluator: after every step they say what the
// stores must contain. Here the same steps run on the generated layers:
//   command    -> the generated controller (use case, execute, projector)
//   save       -> the generated Projector
//   readStream / readSnap -> a process refreshes its copy
//   crash      -> a process loses its copies (ADR-0051)
//   loseReadModel -> the read model stores are replaced by empty ones
// Each process sees the real in-memory stores through proxies that answer
// reads from the process's copy (so a process can act on stale data, exactly
// as in the model) and pass conditional writes through.
//
// usage: runtime_conformance.mjs <dir of the compiled output> <stem>.runtime.fixtures.json
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { join } from "node:path";

const [dir, fixturesPath] = process.argv.slice(2);
const load = (...p) => import(pathToFileURL(join(dir, ...p)).href);
const main = await load("main.js");
const { InMemoryEventStore } = await load("adapters", "gateways", "in_memory_event_store.js");
const schema = await load("adapters", "schema.js");
const { toPlain } = await load("adapters", "plain_json.js");
const fx = JSON.parse(readFileSync(fixturesPath, "utf8"));
const hasModels = fx.readModels.length > 0;
const Projector = hasModels ? (await load("application", "read_models.js")).Projector : undefined;

function canonical(v) {
  if (Array.isArray(v)) return v.map(canonical);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])]));
  return v;
}
const same = (a, b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));

const id = "aggregate-1";
let failures = 0;
let steps = 0;
const seen = {};
const fail = (t, k, what, got, want) => {
  failures++;
  if (failures <= 10) console.error(`trace ${t} step ${k}: ${what}: got ${JSON.stringify(canonical(got))}, want ${JSON.stringify(canonical(want))}`);
};

for (let t = 0; t < fx.traces.length; t++) {
  const events = new InMemoryEventStore();
  const models = hasModels ? main.inMemoryReadModels() : {};
  const procs = [];
  for (let i = 0; i < fx.processes; i++) {
    const p = { known: [], snaps: {} };
    const eventProxy = {
      load: async () => ({ events: p.known, version: p.known.length }),
      append: async (aggregateId, expected, evs, commandId) => {
        const r = await events.append(aggregateId, expected, evs, commandId);
        if (r.ok) p.known = [...p.known, ...evs];
        return r;
      },
      // which command ids are recorded is asked of the store itself (ADR-0052)
      findCommand: (aggregateId, commandId) => events.findCommand(aggregateId, commandId),
    };
    const modelProxies = Object.fromEntries(
      fx.readModels.map((name) => [
        name,
        { load: async () => p.snaps[name], save: (aggregateId, expected, snapshot) => models[name].save(aggregateId, expected, snapshot) },
      ]),
    );
    p.controller = hasModels ? main.createController(eventProxy, modelProxies) : main.createController(eventProxy);
    p.projector = hasModels ? new Projector(eventProxy, modelProxies) : undefined;
    procs.push(p);
  }
  let version = 0;
  for (let k = 0; k < fx.traces[t].steps.length; k++) {
    const step = fx.traces[t].steps[k];
    const p = procs[step.proc];
    steps++;
    if (step.op === "readStream") {
      p.known = [...(await events.load(id)).events];
    } else if (step.op === "readSnap") {
      for (const name of fx.readModels) p.snaps[name] = await models[name].load(id);
    } else if (step.op === "save") {
      if (p.projector) await p.projector.project(id, -1, []);
    } else if (step.op === "crash") {
      // the process restarts with nothing in hand; what it wrote stays stored
      p.known = [];
      p.snaps = {};
    } else if (step.op === "loseReadModel") {
      // the stored read models are gone (fresh stores); the events are not
      if (hasModels) Object.assign(models, main.inMemoryReadModels());
    } else if (step.op === "command") {
      const request = { ...step.request, [fx.idField]: id };
      if (step.commandId !== undefined) request[fx.commandIdField] = step.commandId;
      const vm = await p.controller.dispatch(step.useCase, request);
      seen[step.outcome] = (seen[step.outcome] ?? 0) + 1;
      if (vm.status !== step.outcome) fail(t, k, `status of ${step.useCase}`, vm, step.outcome);
    } else {
      fail(t, k, "unknown step", step.op, "readStream | readSnap | save | command | crash | loseReadModel");
    }
    // what the stores contain now
    const stream = await events.load(id);
    if (stream.version !== step.expect.version) fail(t, k, "version", stream.version, step.expect.version);
    const appended = stream.events.slice(version).map((e) => toPlain(schema.event, e));
    if (!same(appended, step.expect.appended)) fail(t, k, "appended events", appended, step.expect.appended);
    version = stream.version;
    for (const name of fx.readModels) {
      const want = step.expect.readModels[name];
      const snapshot = await models[name].load(id);
      const got = snapshot === undefined ? { position: 0 } : { position: snapshot.position, model: toPlain(schema.readModels[name], snapshot.model) };
      if (got.position !== want.position || (snapshot !== undefined && !same(got.model, want.model))) fail(t, k, `read model ${name}`, got, want);
    }
  }
}
// ADR-0052: a use case given a command id refuses a store that cannot record
// command ids (it would apply a re-sent command twice without saying so);
// the same store works for requests without a command id.
let withoutCommandIds = "not checked";
{
  const first = fx.traces.flatMap((t) => t.steps).find((s) => s.op === "command" && s.outcome === "accepted");
  if (first) {
    const real = new InMemoryEventStore();
    const old = { load: (a) => real.load(a), append: (a, v, e) => real.append(a, v, e) };
    const controller = hasModels ? main.createController(old, main.inMemoryReadModels()) : main.createController(old);
    let refused = false;
    try {
      await controller.dispatch(first.useCase, { ...first.request, [fx.idField]: "a", [fx.commandIdField]: "k" });
    } catch {
      refused = true;
    }
    const plain = await controller.dispatch(first.useCase, { ...first.request, [fx.idField]: "a" });
    withoutCommandIds = refused && plain.status === "accepted" && (await real.load("a")).version > 0 ? "refused with an id, works without" : "WRONG";
  }
}
console.log(JSON.stringify({ traces: fx.traces.length, steps, failures, outcomes: canonical(seen), withoutCommandIds }));
