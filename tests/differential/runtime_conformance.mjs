// Compares a compiled clean-architecture output with the runtime model
// (ADR-0050). The fixtures are traces of DomainC.Runtime.exec, the model
// proved in Lean, run on the IR evaluator: after every step they say what the
// stores must contain. Here the same steps run on the generated layers:
//   command    -> the generated controller (use case, execute, projector)
//   save       -> the generated Projector
//   readStream / readSnap -> a process refreshes its copy
//   deliver    -> the generated Projector receives an earlier notification (ADR-0053)
//   dispatch   -> a round of the generated Dispatcher (ADR-0055)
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
  // ADR-0055: the generated dispatcher, on the stores themselves (it reads fresh)
  const dispatcher = hasModels ? main.createDispatcher(events, models) : undefined;
  // ADR-0053: the notification of every accepted append (version before, events)
  const notifications = [];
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
    } else if (step.op === "dispatch") {
      const r = await dispatcher.runOnce();
      seen[step.outcome] = (seen[step.outcome] ?? 0) + 1;
      if ((r.changes > 0) !== (step.outcome === "dispatched") || !r.current) fail(t, k, "dispatcher round", r, step.outcome);
    } else if (step.op === "deliver") {
      // a notification arrives (again, late, or out of order). If it fits the
      // process's snapshots it is applied as it is, and the process then knows
      // the stream up to its end; otherwise the Projector catches up from what
      // the process knows.
      const n = notifications[step.message];
      const fits = fx.readModels.every((name) => (p.snaps[name]?.position ?? 0) === n.from);
      if (fits) p.known = [...(await events.load(id)).events.slice(0, n.from + n.events.length)];
      if ((step.outcome === "delivered") !== fits) fail(t, k, "whether the notification fits", fits, step.outcome);
      seen[step.outcome] = (seen[step.outcome] ?? 0) + 1;
      await p.projector.project(id, n.from, n.events);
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
      if (vm.status === "accepted") {
        const after = await events.load(id);
        notifications.push({ from: version, events: after.events.slice(version) });
      }
    } else {
      fail(t, k, "unknown step", step.op, "readStream | readSnap | save | command | deliver | dispatch | crash | loseReadModel");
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
// ADR-0055: commands that leave the read models to a dispatcher, and a
// dispatcher that meets an aggregate it cannot bring up to date.
let dispatcherCheck = "not checked";
if (hasModels) {
  const first = fx.traces.flatMap((t) => t.steps).find((s) => s.op === "command" && s.outcome === "accepted");
  const problems = [];
  const real = new InMemoryEventStore();
  const stores = main.inMemoryReadModels();
  let blocked = false;
  const guarded = Object.fromEntries(
    Object.entries(stores).map(([name, s]) => [
      name,
      {
        load: (a) => s.load(a),
        save: async (a, expected, snapshot) => {
          if (blocked && a === "b") throw new Error("read model store is down for b");
          return s.save(a, expected, snapshot);
        },
      },
    ]),
  );
  const { InMemoryCheckpointStore } = await load("adapters", "gateways", "in_memory_checkpoint_store.js");
  const checkpoints = new InMemoryCheckpointStore();
  const controller = main.createController(real, stores, "deferred");
  const d = main.createDispatcher(real, guarded, checkpoints);
  const position = async (a) => Math.min(...(await Promise.all(Object.values(stores).map(async (s) => (await s.load(a))?.position ?? 0))));
  for (const a of ["a", "b"]) {
    const vm = await controller.dispatch(first.useCase, { ...first.request, [fx.idField]: a });
    if (vm.status !== "accepted" || vm.readModelsCurrent !== false) problems.push(`deferred command on ${a}: ${JSON.stringify(vm)}`);
  }
  const lenA = (await real.load("a")).version;
  const lenB = (await real.load("b")).version;
  if ((await position("a")) !== 0 || (await position("b")) !== 0) problems.push("a deferred command updated a read model");
  blocked = true;
  const r1 = await d.runOnce();
  if (r1.changes !== 2 || r1.checkpoint !== 1 || r1.current !== false) problems.push(`round with b blocked: ${JSON.stringify(r1)}`);
  if ((await position("a")) !== lenA || (await position("b")) !== 0) problems.push("after the blocked round: a must be current, b untouched");
  if ((await checkpoints.load("read-models")) !== 1) problems.push("the checkpoint moved past a change that was not applied");
  blocked = false;
  const r2 = await d.runOnce();
  if (r2.changes !== 1 || r2.checkpoint !== 2 || r2.current !== true) problems.push(`round after b recovered: ${JSON.stringify(r2)}`);
  if ((await position("b")) !== lenB) problems.push("b was not brought up to date");
  const r3 = await d.runOnce();
  if (r3.changes !== 0 || r3.checkpoint !== 2 || r3.current !== true) problems.push(`idle round: ${JSON.stringify(r3)}`);
  let refused = false;
  try {
    await main.createDispatcher({ load: (a) => real.load(a), append: (a, v, e) => real.append(a, v, e) }, stores).runOnce();
  } catch {
    refused = true;
  }
  if (!refused) problems.push("a store without changesSince was accepted");
  dispatcherCheck = problems.length === 0 ? "ok" : problems.join("; ");
}
console.log(JSON.stringify({ traces: fx.traces.length, steps, failures, outcomes: canonical(seen), withoutCommandIds, dispatcherCheck }));
