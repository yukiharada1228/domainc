// Replays the traces of the model of driving a saga (ADR-0067 stage 3d,
// `domainc testgen --runtime` on a saga) against the compiled layers that
// drive it, and compares the saga store after every step with the model's.
//
// usage: saga_conformance.mjs <dir of the compiled output> <fixtures.json>
// Two processes are two runners over the same in-memory saga store. The
// participants are played by a gateway that answers each send as the trace
// says, after checking that the runner sends the command the model sends,
// with the same id. A send marked "crash" throws after answering; one marked
// "interrupt" lets the other process run a whole round first.
// Prints one JSON line per trace ("ok" or the first difference) and a summary.
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { join } from "node:path";

const [dir, fixturesPath] = process.argv.slice(2);
const load = (p) => import(pathToFileURL(join(dir, p)).href);
const { createSagaRunner } = await load("main.js");
const { fromPlain, toPlain } = await load("adapters/plain_json.js");
const { InMemorySagaStore } = await load("adapters/gateways/in_memory_saga_store.js");
const schema = await load("adapters/schema.js");

function canonical(v) {
  if (Array.isArray(v)) return v.map(canonical);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])]));
  return v;
}
const show = (v) => JSON.stringify(canonical(v));
class Mismatch extends Error {}

const fixtures = JSON.parse(readFileSync(fixturesPath, "utf8"));
let failed = 0;
let steps = 0;
for (const [t, trace] of fixtures.traces.entries()) {
  const store = new InMemorySagaStore();
  let queue = [];
  let runners = [];
  const gateway = {
    async send(sagaId, command, commandId) {
      const want = queue.shift();
      if (want === undefined) throw new Mismatch(`sent ${commandId} ${show(toPlain(schema.command, command))}; the model sends nothing more`);
      const got = { commandId, command: toPlain(schema.command, command) };
      if (show(got) !== show({ commandId: want.commandId, command: want.command }))
        throw new Mismatch(`sent ${show(got)}; the model sends ${show({ commandId: want.commandId, command: want.command })}`);
      if (want.interrupt !== undefined) await runners[want.interrupt].runOnce(sagaId);
      if (want.crash === true) throw new Error("crashed after the participant recorded the command");
      return want.answer;
    },
  };
  for (let p = 0; p < fixtures.processes; p++) runners.push(createSagaRunner(gateway, store));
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
      }
      if (step.result !== undefined && show(result) !== show(step.result)) throw new Mismatch(`result ${show(result)}; the model's is ${show(step.result)}`);
      const stream = await store.load(trace.sagaId);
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
  if (problem !== undefined) failed += 1;
  console.log(JSON.stringify({ trace: t, ok: problem === undefined, ...(problem === undefined ? {} : { problem }) }));
}
console.log(JSON.stringify({ traces: fixtures.traces.length, steps, failed }));
process.exit(failed === 0 ? 0 : 1);
