// Replays the traces of the model of driving a saga (ADR-0067 stages 3d to 5,
// `domainc testgen --runtime` on a saga) against the compiled layers that
// drive it, and compares the saga store after every step with the model's.
//
// usage: saga_conformance.mjs <dir of the compiled output> <fixtures.json> [sqlite]
// Two processes are two runners over the same saga store and the same
// checkpoints: in memory, or (with "sqlite") the SQLite adapters, each
// process with its own connection to one file. The participants are played
// by a gateway that answers each send as the trace says, after checking that
// the runner sends the command the model sends, with the same id. A send
// marked "crash" throws after answering; one marked "interrupt" lets the
// other process run a whole round first.
// Stage 4: "emit" appends to a participant feed (appends recorded with a
// saga id, as `sagaChangesSince` returns them); "deliver" runs `deliver` on
// it, after losing the checkpoint ("lose"), crashing at an append
// ("crashAt": its sequence), or with the other process delivering everything
// between reading the feed and recording ("interrupt"). After every step, no
// input id (so no event of the feed) is recorded twice in the saga store.
// Stage 5: two feeds ("feed": "parts", or "timer", whose events are the
// timeouts the timer's `fired` is translated to), each with its own
// checkpoint; a send marked "race" lets the other process deliver the timer
// feed before the runner records the result.
// Prints one JSON line per trace ("ok" or the first difference) and a summary.
import { mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { pathToFileURL } from "node:url";
import { join } from "node:path";

const [dir, fixturesPath, mode] = process.argv.slice(2);
const load = (p) => import(pathToFileURL(join(dir, p)).href);
const { createSagaRunner, sqliteSagaStores } = await load("main.js");
const { fromPlain, toPlain } = await load("adapters/plain_json.js");
const { InMemorySagaStore } = await load("adapters/gateways/in_memory_saga_store.js");
const { InMemoryCheckpointStore } = await load("adapters/gateways/in_memory_checkpoint_store.js");
const schema = await load("adapters/schema.js");
const { DatabaseSync } = mode === "sqlite" ? await import("node:sqlite") : {};

function canonical(v) {
  if (Array.isArray(v)) return v.map(canonical);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])]));
  return v;
}
const show = (v) => JSON.stringify(canonical(v));
class Mismatch extends Error {}
const FEEDS = ["parts", "timer"];

const fixtures = JSON.parse(readFileSync(fixturesPath, "utf8"));
let failed = 0;
let steps = 0;
for (const [t, trace] of fixtures.traces.entries()) {
  // one store and one set of checkpoints per process (the same ones in memory)
  const stores = [];
  const dbs = [];
  if (mode === "sqlite") {
    const file = join(mkdtempSync(join(tmpdir(), "saga-conf-")), "saga.db");
    for (let p = 0; p < fixtures.processes; p++) {
      const db = new DatabaseSync(file);
      db.exec("PRAGMA busy_timeout = 5000");
      dbs.push(db);
      stores.push(sqliteSagaStores(db));
    }
  } else {
    const kept = { store: new InMemorySagaStore(), checkpoints: new InMemoryCheckpointStore() };
    for (let p = 0; p < fixtures.processes; p++) stores.push(kept);
  }
  let queue = [];
  const runners = [];
  const gateway = {
    async send(sagaId, command, commandId) {
      const want = queue.shift();
      if (want === undefined) throw new Mismatch(`sent ${commandId} ${show(toPlain(schema.command, command))}; the model sends nothing more`);
      const got = { commandId, command: toPlain(schema.command, command) };
      if (show(got) !== show({ commandId: want.commandId, command: want.command }))
        throw new Mismatch(`sent ${show(got)}; the model sends ${show({ commandId: want.commandId, command: want.command })}`);
      if (want.interrupt !== undefined) await runners[want.interrupt].runOnce(sagaId);
      if (want.race !== undefined) await runners[want.race].deliver("timer", sources.timer, translate);
      if (want.crash === true) throw new Error("crashed after the participant recorded the command");
      return want.answer;
    },
  };
  for (let p = 0; p < fixtures.processes; p++) runners.push(createSagaRunner(gateway, stores[p].store, stores[p].checkpoints));
  // the feeds
  const feeds = Object.fromEntries(FEEDS.map((f) => [f, []]));
  let crashAt;
  let interruptBy;
  const sources = Object.fromEntries(FEEDS.map((f) => [f, {
    async sagaChangesSince(sequence) {
      const read = feeds[f].filter((c) => c.sequence > sequence);
      if (interruptBy !== undefined) {
        const q = interruptBy;
        interruptBy = undefined;
        await runners[q].deliver(f, sources[f], translate);
      }
      return read;
    },
  }]));
  function translate(event, change) {
    if (crashAt !== undefined && change.sequence === crashAt) throw new Error("crashed while delivering");
    if (event === null) return undefined;
    const parsed = fromPlain(schema.input, event);
    if (!parsed.ok) throw new Mismatch(`the trace's event does not parse: ${parsed.message}`);
    return parsed.value;
  }
  let problem;
  for (const [k, step] of trace.steps.entries()) {
    steps += 1;
    try {
      let result;
      const runner = runners[step.proc];
      if (step.op === "fact") {
        const parsed = fromPlain(schema.input, step.input);
        if (!parsed.ok) throw new Mismatch(`the trace's input does not parse: ${parsed.message}`);
        result = await runner.recordFact(trace.sagaId, step.id, parsed.value);
      } else if (step.op === "run") {
        queue = [...step.sends];
        try {
          const r = await runner.runOnce(trace.sagaId);
          result = { sent: r.sent, recorded: r.recorded, retry: r.retry };
        } catch (e) {
          if (e instanceof Mismatch) throw e;
          result = { error: e.message };
        }
        if (queue.length > 0) throw new Mismatch(`the model also sends ${show(queue)}`);
      } else if (step.op === "emit") {
        feeds[step.feed].push({ sequence: step.sequence, aggregateId: step.aggregateId, sagaId: step.sagaId, version: step.version, events: step.events });
      } else if (step.op === "deliver") {
        if (step.lose === true) await stores[step.proc].checkpoints.save(`saga-feed:${step.feed}`, 0);
        crashAt = step.crashAt;
        interruptBy = step.interrupt;
        try {
          const r = await runner.deliver(step.feed, sources[step.feed], translate);
          result = { changes: r.changes, recorded: r.recorded, checkpoint: r.checkpoint, sagas: r.sagas };
        } catch (e) {
          if (e instanceof Mismatch) throw e;
          result = { error: e.message };
        }
        crashAt = undefined;
        interruptBy = undefined;
      }
      if (step.result !== undefined && show(result) !== show(step.result)) throw new Mismatch(`result ${show(result)}; the model's is ${show(step.result)}`);
      const stream = await stores[0].store.load(trace.sagaId);
      const ids = stream.inputs.map((x) => x.id);
      if (new Set(ids).size !== ids.length) throw new Mismatch(`an input is recorded twice: ${show(ids)}`);
      const v = await runners[0].view(trace.sagaId);
      const got = {
        version: stream.version,
        log: stream.inputs.map((x) => ({ id: x.id, input: toPlain(schema.input, x.input) })),
        state: toPlain(schema.state, v.state),
        terminal: v.terminal,
        completed: v.completed,
        pending: v.pending.map((c) => `${c.input}/${c.index}`),
      };
      if (show(got) !== show(step.expect)) throw new Mismatch(`the saga store holds ${show(got)}; the model's holds ${show(step.expect)}`);
    } catch (e) {
      problem = `step ${k} (${step.op}, process ${step.proc}): ${e instanceof Mismatch ? e.message : `threw: ${e.message}`}`;
      break;
    }
  }
  for (const db of dbs) db.close();
  if (problem !== undefined) failed += 1;
  console.log(JSON.stringify({ trace: t, ok: problem === undefined, ...(problem === undefined ? {} : { problem }) }));
}
console.log(JSON.stringify({ traces: fixtures.traces.length, steps, failed }));
process.exit(failed === 0 ? 0 : 1);
