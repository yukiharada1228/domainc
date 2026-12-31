// A stress test of the layers that drive a saga over SQLite (ADR-0067 stage
// 7): several OS processes write to the same files at once, then the result
// is checked. A random check, neither a proof nor exhaustive.
//
// usage: saga_stress.mjs <dir of the compiled saga> <dir of a compiled
//   participant (--arch clean of an aggregate entry)> <fixtures.json> <seed>
//   [workers=4] [ops=80]
// (internal) saga_stress.mjs worker <saga dir> <participant dir> <fixtures>
//   <work dir> <seed> <ops> <kill budget>
//
// Files (as in stage 6): saga.db (the saga store and the checkpoints),
// parts.db and timer.db (the feeds: the participant's generated event store,
// used with the harness's event type), participant.db (the participant that
// applies the saga's commands: the generated event store, a command applied
// at most once by its id, a refusal recorded with `refuse`; accepted or
// refused by a hash of the command id). Each process opens its own
// connections and repeats random operations on a few saga instances:
// recordFact (new ids and ids recorded before), runOnce, deliver (both
// feeds), appends to a feed with a saga id, losing a checkpoint. A process
// may kill itself (SIGKILL) after the participant recorded a command or in
// the middle of a delivery; another process with new connections takes its
// place. SQLITE_BUSY counts as a retry; any other failure is a problem.
//
// Afterwards one process settles everything (deliver and runOnce until
// nothing is left) and checks, for each saga instance:
// - no input id is recorded twice;
// - the participant applied or refused each command id at most once, and
//   every result recorded in the saga store is what the participant recorded;
// - the stored log is a configuration the model can reach: each result is for
//   a command issued by an earlier input and not answered yet (the check of
//   `saga_log_reachable`), and the generated `view` is the fold of `react`;
// - nothing is pending once settled;
// - every event of a feed for the instance that translates into an input is
//   recorded exactly once;
// - a given-up instance has issued the compensation of each accepted command
//   that has one (`saga.compensates`); with a timer participant (Checkout), a
//   decided instance has issued the timer's `cancel`.
// Prints one JSON line: { ok, problems, counts }.
import { spawn } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { DatabaseSync } from "node:sqlite";

const SAGAS = ["s0", "s1", "s2", "s3"];
const FEEDS = ["parts", "timer"];
const script = fileURLToPath(import.meta.url);

function rng(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
function hash(s) {
  let h = 2166136261;
  for (const ch of s) h = Math.imul(h ^ ch.charCodeAt(0), 16777619) >>> 0;
  return h;
}
function canonical(v) {
  if (Array.isArray(v)) return v.map(canonical);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])]));
  return v;
}
const show = (v) => JSON.stringify(canonical(v));
const busy = (e) => /SQLITE_BUSY|database is locked/i.test(String(e?.message ?? e));

async function layers(dir, partDir) {
  const load = (p) => import(pathToFileURL(join(dir, p)).href);
  const loadPart = (p) => import(pathToFileURL(join(partDir, p)).href);
  return {
    main: await load("main.js"),
    runner: await load("application/saga_runner.js"),
    domain: await load(`domain/${readdirSync(join(dir, "domain")).find((f) => f.endsWith(".js"))}`),
    plain: await load("adapters/plain_json.js"),
    schema: await load("adapters/schema.js"),
    SqliteEventStore: (await loadPart("adapters/gateways/sqlite_event_store.js")).SqliteEventStore,
    createSchema: (await loadPart("adapters/gateways/sqlite.js")).createSchema,
  };
}

function open(L, work) {
  const dbs = [];
  const db = (name) => {
    const d = new DatabaseSync(join(work, name));
    d.exec("PRAGMA busy_timeout = 10000");
    dbs.push(d);
    return d;
  };
  const identity = { encode: (e) => e, decode: (j) => j };
  const sagaStores = L.main.sqliteSagaStores(db("saga.db"));
  const eventStore = (name) => {
    const d = db(name);
    L.createSchema(d);
    return new L.SqliteEventStore(d, identity);
  };
  return {
    sagaStores,
    feeds: Object.fromEntries(FEEDS.map((f) => [f, eventStore(`${f}.db`)])),
    participant: eventStore("participant.db"),
    close: () => dbs.forEach((d) => d.close()),
  };
}

// the inputs a feed's events carry: the facts of the fixtures, and the timeout
function pools(fixtures) {
  const facts = new Map();
  for (const tr of fixtures.traces) for (const st of tr.steps) if (st.op === "fact") facts.set(show(st.input), st.input);
  return { facts: [...facts.values()], timerInput: fixtures.timerInput };
}
function toInput(fixtures, event) {
  if (event !== null && typeof event === "object" && "fact" in event) return event.fact;
  if (event !== null && typeof event === "object" && "fired" in event) return fixtures.timerInput;
  return null;
}

// the participant: applies a command at most once by its id, or records its refusal
function participantGateway(L, participant, { retry, onRecorded }) {
  return {
    async send(sagaId, command, commandId) {
      if (retry()) return "retry";
      const agg = `p-${sagaId}`;
      const refuse = hash(commandId) % 4 === 0;
      for (let attempt = 0; attempt < 100; attempt++) {
        const { version } = await participant.load(agg);
        const r = refuse
          ? await participant.refuse(agg, version, commandId)
          : await participant.append(agg, version, [{ command: L.plain.toPlain(L.schema.command, command) }], commandId);
        if ("actualVersion" in r) continue;
        const answer = r.ok ? (refuse ? "refused" : "accepted") : "duplicate" in r ? "accepted" : "refused";
        onRecorded();
        return answer;
      }
      return "retry";
    },
  };
}

async function worker([dir, partDir, fixturesPath, work, seedS, opsS, killS]) {
  const L = await layers(dir, partDir);
  const fixtures = JSON.parse(readFileSync(fixturesPath, "utf8"));
  const { facts } = pools(fixtures);
  const random = rng(Number(seedS));
  const pick = (xs) => xs[Math.floor(random() * xs.length)];
  const kill = Number(killS) > 0;
  const counts = {};
  const bump = (k) => (counts[k] = (counts[k] ?? 0) + 1);
  const S = open(L, work);
  const die = () => process.kill(process.pid, "SIGKILL");
  const gateway = participantGateway(L, S.participant, {
    retry: () => random() < 0.08,
    onRecorded: () => {
      if (kill && random() < 0.03) die();
    },
  });
  const runner = L.main.createSagaRunner(gateway, S.sagaStores.store, S.sagaStores.checkpoints);
  const translate = (event) => {
    if (kill && random() < 0.005) die();
    const p = toInput(fixtures, event);
    if (p === null) return undefined;
    const parsed = L.plain.fromPlain(L.schema.input, p);
    if (!parsed.ok) throw new Error(`a feed event does not parse: ${parsed.message}`);
    return parsed.value;
  };
  for (let k = 0; k < Number(opsS); k++) {
    const r = random();
    const sagaId = pick(SAGAS);
    try {
      if (r < 0.15) {
        const parsed = L.plain.fromPlain(L.schema.input, pick(facts));
        await runner.recordFact(sagaId, `f${Math.floor(random() * 20)}`, parsed.value);
        bump("fact");
      } else if (r < 0.55) {
        await runner.runOnce(sagaId);
        bump("run");
      } else if (r < 0.7) {
        const feed = pick(FEEDS);
        await runner.deliver(feed, S.feeds[feed], translate);
        bump("deliver");
      } else if (r < 0.9) {
        const feed = pick(FEEDS);
        const agg = feed === "timer" ? `t${Math.floor(random() * 2)}` : `a${Math.floor(random() * 3)}`;
        const n = 1 + Math.floor(random() * 2);
        const events = [];
        for (let i = 0; i < n; i++)
          events.push(random() < 1 / 7 ? { other: null } : feed === "timer" ? { fired: { deadline: agg } } : { fact: pick(facts) });
        for (let attempt = 0; attempt < 100; attempt++) {
          const { version } = await S.feeds[feed].load(agg);
          const a = await S.feeds[feed].append(agg, version, events, undefined, sagaId);
          if (a.ok) break;
        }
        bump("emit");
      } else {
        await S.sagaStores.checkpoints.save(`saga-feed:${pick(FEEDS)}`, 0);
        bump("lose");
      }
    } catch (e) {
      if (busy(e)) {
        bump("busy");
        continue;
      }
      writeFileSync(join(work, `problem-${seedS}.txt`), `${e?.stack ?? e}`);
      S.close();
      process.exit(3);
    }
  }
  S.close();
  writeFileSync(join(work, `counts-${seedS}.json`), JSON.stringify(counts));
  process.exit(0);
}

function runWorker(args) {
  return new Promise((resolve) => {
    const p = spawn(process.execPath, [script, "worker", ...args], { stdio: ["ignore", "ignore", "inherit"] });
    p.on("exit", (code, signal) => resolve({ code, signal }));
  });
}

async function main([dir, partDir, fixturesPath, seedS, workersS = "4", opsS = "80"]) {
  const work = mkdtempSync(join(tmpdir(), "saga-stress-"));
  const seed = Number(seedS);
  const workers = Number(workersS);
  const problems = [];
  const totals = { kills: 0, workers: 0 };
  // a slot runs a worker; a worker that killed itself is replaced (twice at most)
  const slot = async (w) => {
    for (let gen = 0; gen < 3; gen++) {
      const s = seed * 1000 + w * 10 + gen;
      const { code, signal } = await runWorker([dir, partDir, fixturesPath, work, String(s), opsS, String(2 - gen)]);
      totals.workers += 1;
      if (signal === "SIGKILL") {
        totals.kills += 1;
        continue;
      }
      if (code !== 0) {
        let why = `exit ${code} ${signal ?? ""}`;
        try {
          why = readFileSync(join(work, `problem-${s}.txt`), "utf8");
        } catch {}
        problems.push(`worker ${s}: ${why.split("\n").slice(0, 3).join(" | ")}`);
      }
      return;
    }
  };
  await Promise.all(Array.from({ length: workers }, (_, w) => slot(w)));
  const counts = { ...totals };
  for (const f of readdirSync(work).filter((f) => f.startsWith("counts-"))) {
    for (const [k, n] of Object.entries(JSON.parse(readFileSync(join(work, f), "utf8")))) counts[k] = (counts[k] ?? 0) + n;
  }
  if (problems.length === 0) problems.push(...(await settleAndCheck(dir, partDir, fixturesPath, work, counts)));
  console.log(JSON.stringify({ ok: problems.length === 0, problems: problems.slice(0, 10), counts }));
  process.exit(problems.length === 0 ? 0 : 1);
}

async function settleAndCheck(dir, partDir, fixturesPath, work, counts) {
  const L = await layers(dir, partDir);
  const fixtures = JSON.parse(readFileSync(fixturesPath, "utf8"));
  const S = open(L, work);
  const problems = [];
  const gateway = participantGateway(L, S.participant, { retry: () => false, onRecorded: () => {} });
  const runner = L.main.createSagaRunner(gateway, S.sagaStores.store, S.sagaStores.checkpoints);
  const translate = (event) => {
    const p = toInput(fixtures, event);
    return p === null ? undefined : L.plain.fromPlain(L.schema.input, p).value;
  };
  // settle: deliver both feeds and run every instance until nothing is left
  for (let round = 0; ; round++) {
    if (round > 50) {
      problems.push("did not settle in 50 rounds");
      break;
    }
    let done = 0;
    for (const f of FEEDS) done += (await runner.deliver(f, S.feeds[f], translate)).recorded;
    for (const s of SAGAS) done += (await runner.runOnce(s)).sent;
    if (done === 0) break;
  }
  const plainCmd = (c) => show(L.plain.toPlain(L.schema.command, c));
  const pdb = new DatabaseSync(join(work, "participant.db"));
  const applied = new Set(pdb.prepare("SELECT command_id FROM domainc_appends WHERE command_id IS NOT NULL").all().map((r) => r.command_id));
  const refused = new Set(pdb.prepare("SELECT command_id FROM domainc_refusals").all().map((r) => r.command_id));
  for (const r of pdb.prepare("SELECT command_id, COUNT(*) AS n FROM domainc_appends WHERE command_id IS NOT NULL GROUP BY aggregate_id, command_id HAVING n > 1").all())
    problems.push(`the participant applied ${r.command_id} ${r.n} times`);
  for (const id of applied) if (refused.has(id)) problems.push(`the participant applied and refused ${id}`);
  pdb.close();
  // the feeds' events per instance
  const fromFeeds = new Map(SAGAS.map((s) => [s, []]));
  for (const f of FEEDS) {
    for (const ch of await S.feeds[f].sagaChangesSince(0)) {
      ch.events.forEach((ev, i) => {
        if (toInput(fixtures, ev) !== null) fromFeeds.get(ch.sagaId)?.push(`fact:${L.runner.eventId(f, ch.aggregateId, ch.version + i + 1)}`);
      });
    }
  }
  const states = {};
  for (const s of SAGAS) {
    const stream = await S.sagaStores.store.load(s);
    const ids = stream.inputs.map((x) => x.id);
    if (new Set(ids).size !== ids.length) problems.push(`${s}: an input id is recorded twice`);
    // the log is reachable: each result answers a pending command, once
    for (let k = 0; k < stream.inputs.length; k++) {
      const x = stream.inputs[k];
      if (!x.id.startsWith("reply:")) continue;
      const before = L.runner.view({ inputs: stream.inputs.slice(0, k), version: k });
      const [j, n] = x.id.slice(6).split("/").map(Number);
      const c = before.pending.find((p) => p.input === j && p.index === n);
      if (c === undefined) {
        problems.push(`${s}: result ${x.id} at ${k} answers no pending command`);
        continue;
      }
      const rt = L.domain.replyTo(x.input);
      if (rt._tag !== "Some" || plainCmd(rt.value[0]) !== plainCmd(c.command)) problems.push(`${s}: result ${x.id} is not the result of its command`);
      const cid = L.runner.commandId(s, c);
      const ok = rt._tag === "Some" && rt.value[1];
      if (ok ? !applied.has(cid) : !refused.has(cid)) problems.push(`${s}: ${x.id} records ${ok ? "accepted" : "refused"}; the participant did not (${cid})`);
    }
    // the view is the fold of react
    let state = L.domain.initial;
    for (const x of stream.inputs) state = L.domain.react(state, x.input)[0];
    const v = L.runner.view(stream);
    if (show(L.plain.toPlain(L.schema.state, state)) !== show(L.plain.toPlain(L.schema.state, v.state))) problems.push(`${s}: the view is not the fold of react`);
    if (v.pending.length > 0) problems.push(`${s}: ${v.pending.length} commands pending once settled`);
    // feed events: exactly once
    const want = fromFeeds.get(s);
    for (const id of new Set(want)) {
      const n = ids.filter((x) => x === id).length;
      if (n !== 1) problems.push(`${s}: the feed event ${id} is recorded ${n} times`);
    }
    for (const id of ids) if (/^fact:(parts|timer)\//.test(id) && !want.includes(id)) problems.push(`${s}: ${id} is not an event of a feed`);
    // compensations; the timer's cancel
    const issued = new Set(v.issued.map((c) => plainCmd(c.command)));
    if (v.terminal && !v.completed) {
      for (const x of stream.inputs) {
        const rt = L.domain.replyTo(x.input);
        if (rt._tag !== "Some" || !rt.value[1]) continue;
        const k = L.domain.compensation(rt.value[0]);
        if (k._tag === "Some" && !issued.has(plainCmd(k.value))) problems.push(`${s}: given up without the compensation ${plainCmd(k.value)}`);
      }
    }
    const timerCancel = [...issued].some((c) => { const j = JSON.parse(c); return j?.kind === "timer" && j?.c?.kind === "cancel"; });
    const timerUsed = [...issued].some((c) => JSON.parse(c)?.kind === "timer");
    if (v.terminal && timerUsed && !timerCancel) problems.push(`${s}: decided without cancelling its deadline`);
    states[s] = v.terminal ? (v.completed ? "completed" : "given up") : "open";
    counts[`saga.${states[s]}`] = (counts[`saga.${states[s]}`] ?? 0) + 1;
    counts.inputs = (counts.inputs ?? 0) + stream.inputs.length;
  }
  S.close();
  return problems;
}

const argv = process.argv.slice(2);
if (argv[0] === "worker") await worker(argv.slice(1));
else await main(argv);
