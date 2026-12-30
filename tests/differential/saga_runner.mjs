// Runs a saga scenario against the compiled layers that drive a saga
// (ADR-0067 stage 3b). The participants are played by a gateway that records,
// per command id, what it answered the first time (as a participant of
// `--arch clean` records an applied or refused command id) and answers a
// re-sent id the same way. Prints one canonical JSON line per step.
//
// usage: saga_runner.mjs <dir of the compiled output> <scenario.json>
// A step is { "op": "record", "saga", "id", "input" } (a fact, plain JSON) or
// { "op": "run", "saga", "outcomes": [...] }: the answers to the commands sent
// for the first time in this round, in order ("accepted" | "refused" |
// "retry"; missing: "retry"). With "crash": true the gateway throws after
// the participant recorded the first command of the round (the runner stops
// before recording its result).
//
// ADR-0067 stage 3c: { "op": "deliver", "feed", "saga", "changes": [...] }
// adds the changes (appends recorded with a saga id: sequence, aggregateId,
// sagaId, version, events) to the participant `feed` and lets the runner read
// it; an event { "input": <plain JSON> } is translated into that input, any
// other event into nothing. With "fromStart": true the checkpoint of the feed
// is lost first (the round reads every change again). { "op": "reopen" }
// opens the stores again (with SQLite: a new connection to the same file).
// With a third argument "sqlite" the saga store and the checkpoints are those
// over SQLite (node:sqlite), in a file of the given directory.
import { mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { pathToFileURL } from "node:url";
import { join } from "node:path";

const [dir, scenarioPath, mode] = process.argv.slice(2);
const load = (p) => import(pathToFileURL(join(dir, p)).href);
const { createSagaRunner, sqliteSagaStores } = await load("main.js");
const { fromPlain, toPlain } = await load("adapters/plain_json.js");
const schema = await load("adapters/schema.js");

function canonical(v) {
  if (Array.isArray(v)) return v.map(canonical);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])]));
  return v;
}

class Participants {
  constructor() {
    this.recorded = new Map();
    this.queue = [];
    this.crash = false;
    this.sends = [];
  }
  async send(sagaId, command, commandId) {
    this.sends.push({ commandId, command: toPlain(schema.command, command) });
    let outcome = this.recorded.get(commandId);
    if (outcome === undefined) {
      outcome = this.queue.shift() ?? "retry";
      if (outcome !== "retry") this.recorded.set(commandId, outcome);
    }
    if (this.crash) {
      this.crash = false;
      throw new Error("crashed after the participant recorded the command");
    }
    return outcome;
  }
}

const participants = new Participants();
let open;
if (mode === "sqlite") {
  const { DatabaseSync } = await import("node:sqlite");
  const file = join(mkdtempSync(join(tmpdir(), "saga-")), "saga.db");
  let db;
  open = () => {
    if (db !== undefined) db.close();
    db = new DatabaseSync(file);
    db.exec("PRAGMA busy_timeout = 5000");
    return sqliteSagaStores(db);
  };
} else {
  // in memory: reopening keeps the same stores
  const { InMemorySagaStore } = await load("adapters/gateways/in_memory_saga_store.js");
  const { InMemoryCheckpointStore } = await load("adapters/gateways/in_memory_checkpoint_store.js");
  const kept = { store: new InMemorySagaStore(), checkpoints: new InMemoryCheckpointStore() };
  open = () => kept;
}
let stores = open();
const runnerOf = (s) => createSagaRunner(participants, s.store, s.checkpoints);
let runner = runnerOf(stores);
const checkpointsOf = (s) => s.checkpoints;
const feeds = new Map();
const feedOf = (name) => {
  if (!feeds.has(name)) {
    const changes = [];
    feeds.set(name, { changes, sagaChangesSince: async (n) => changes.filter((c) => c.sequence > n) });
  }
  return feeds.get(name);
};
const translate = (event) => {
  if (event === null || typeof event !== "object" || !("input" in event)) return undefined;
  const parsed = fromPlain(schema.input, event.input);
  if (!parsed.ok) throw new Error("invalid input");
  return parsed.value;
};
const at = (c) => `${c.input}/${c.index}`;
for (const step of JSON.parse(readFileSync(scenarioPath, "utf8"))) {
  participants.sends = [];
  participants.queue = [...(step.outcomes ?? [])];
  participants.crash = step.crash === true;
  let out;
  if (step.op === "reopen") {
    stores = open();
    runner = runnerOf(stores);
    console.log(JSON.stringify({ step: "reopen" }));
    continue;
  }
  if (step.op === "deliver") {
    const feed = feedOf(step.feed);
    feed.changes.push(...(step.changes ?? []));
    if (step.fromStart === true) await checkpointsOf(stores).save(`saga-feed:${step.feed}`, 0);
    try {
      const r = await runner.deliver(step.feed, feed, translate);
      out = { changes: r.changes, recorded: r.recorded, checkpoint: r.checkpoint, sagas: r.sagas };
    } catch (e) {
      out = { error: e.message };
    }
  } else if (step.op === "record") {
    const parsed = fromPlain(schema.input, step.input);
    if (!parsed.ok) out = { error: "invalid input" };
    else {
      try {
        out = { result: await runner.recordFact(step.saga, step.id, parsed.value) };
      } catch (e) {
        out = { error: e.message };
      }
    }
  } else {
    try {
      const r = await runner.runOnce(step.saga);
      out = { sent: r.sent, recorded: r.recorded, retry: r.retry };
    } catch (e) {
      out = { error: e.message };
    }
  }
  const v = await runner.view(step.saga);
  out.sends = participants.sends;
  out.view = {
    state: toPlain(schema.state, v.state),
    terminal: v.terminal,
    completed: v.completed,
    version: v.version,
    issued: v.issued.map((c) => ({ at: at(c), command: toPlain(schema.command, c.command) })),
    pending: v.pending.map(at),
  };
  console.log(JSON.stringify(canonical({ step: step.op, saga: step.saga, ...out })));
}
