// The generated SQLite gateways (ADR-0057) under several processes and under
// processes that stop in the middle of a write. What a single process cannot
// show: the conformance kit's own checks run in one process.
//
//   race  <dist> <fixtures>   several processes send commands to one aggregate
//                             at the same time, through the generated
//                             controller, each on its own connection
//   crash <dist> <fixtures>   a process is killed (SIGKILL) before its k-th
//                             SQL statement, for every k; the database is
//                             inspected, then a new process carries on
//
//   rebuild <dist> <fixtures> the rows of the read models are damaged with SQL
//                             (a wrong position; data that cannot be read),
//                             then rebuilt (ADR-0058)
//
// All print one JSON line: { ok, problems: [...], ... }.
// (worker-race / worker-crash are the child processes.)
import { spawn, spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { DatabaseSync } from "node:sqlite";

const [mode, dist, fixturesPath, ...rest] = process.argv.slice(2);
const load = (...p) => import(pathToFileURL(join(dist, ...p)).href);
const main = await load("main.js");
const schema = await load("adapters", "schema.js");
const { toPlain } = await load("adapters", "plain_json.js");
const fx = JSON.parse(readFileSync(fixturesPath, "utf8"));
const names = fx.readModels;
const self = fileURLToPath(import.meta.url);
const pause = (ms) => Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms);
const canonical = (v) =>
  Array.isArray(v) ? v.map(canonical) : v !== null && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])])) : v;
const same = (a, b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
const tmp = () => join(mkdtempSync(join(tmpdir(), "domainc-sqlite-")), "app.db");
const open = (path) => new DatabaseSync(path, { timeout: 30000 });
const controllerOf = (stores) => (names.length > 0 ? main.createController(stores.events, stores.readModels) : main.createController(stores.events));
/** The distinct commands of the traces, in order of first appearance. */
function commands() {
  const seen = new Set();
  const out = [];
  for (const t of fx.traces)
    for (const s of t.steps) {
      const key = JSON.stringify([s.useCase, canonical(s.request)]);
      if (s.op !== "command" || seen.has(key)) continue;
      seen.add(key);
      out.push({ useCase: s.useCase, request: s.request });
    }
  return out;
}
const plainEvents = (events) => events.map((e) => toPlain(schema.event, e));
async function readModelsOf(stores, id) {
  const out = {};
  for (const name of names) {
    const s = await stores.readModels[name].load(id);
    out[name] = s === undefined ? { position: 0 } : { position: s.position, model: toPlain(schema.readModels[name], s.model) };
  }
  return out;
}
/** What a projection of the stored stream is: a fresh in-memory read model caught up from it. */
async function projected(stores, id) {
  if (names.length === 0) return {};
  const { Projector } = await load("application", "read_models.js");
  const fresh = main.inMemoryReadModels();
  await new Projector(stores.events, fresh).catchUp(id);
  return readModelsOf({ readModels: fresh }, id);
}

// ---------------------------------------------------------------- race
const WORKERS = 4;
const ROUNDS = 30;

if (mode === "worker-race") {
  const [path, worker, go] = rest;
  const stores = main.sqliteStores(open(path));
  // between reading the stream and appending, other processes get their turn
  const slow = { ...stores, events: Object.assign(Object.create(stores.events), { load: async (a) => { const s = await stores.events.load(a); pause(2); return s; } }) };
  const controller = controllerOf(slow);
  const cmds = commands();
  while (!existsSync(go)) pause(1);
  const out = [];
  const last = {};
  for (let r = 0; r < ROUNDS; r++) {
    const c = cmds[(Number(worker) * 7 + r) % cmds.length];
    const vm = await controller.dispatch(c.useCase, { ...c.request, [fx.idField]: "race", [fx.commandIdField]: `w${worker}-${r}` });
    out.push({ status: vm.status, version: vm.version, events: vm.events });
    // read models never go back (also as seen from another process)
    for (const name of names) {
      const p = (await stores.readModels[name].load("race"))?.position ?? 0;
      if (p < (last[name] ?? 0)) out.push({ status: "READ MODEL WENT BACK", name, from: last[name], to: p });
      last[name] = Math.max(last[name] ?? 0, p);
    }
  }
  // the same command, with the same id, from every process
  const c = cmds.find((x) => x.useCase === rest[3]) ?? cmds[0];
  const vm = await controller.dispatch(c.useCase, { ...JSON.parse(rest[4]), [fx.idField]: "same", [fx.commandIdField]: "one-id" });
  out.push({ same: vm.status, events: vm.events });
  console.log(JSON.stringify(out));
  process.exit(0);
}

if (mode === "race") {
  const path = tmp();
  main.sqliteStores(open(path)); // creates the tables before the workers start
  const go = path + ".go";
  const first = fx.traces.flatMap((t) => t.steps).find((s) => s.op === "command" && s.outcome === "accepted");
  const children = [];
  for (let w = 0; w < WORKERS; w++) {
    children.push(
      new Promise((resolve) => {
        const child = spawn(process.execPath, [self, "worker-race", dist, fixturesPath, path, String(w), go, first.useCase, JSON.stringify(first.request)], { stdio: ["ignore", "pipe", "pipe"] });
        let stdout = "";
        let stderr = "";
        child.stdout.on("data", (d) => (stdout += d));
        child.stderr.on("data", (d) => (stderr += d));
        child.on("close", (code) => resolve({ code, stdout, stderr }));
      }),
    );
  }
  pause(300);
  writeFileSync(go, "");
  const results = await Promise.all(children);
  const problems = [];
  const all = [];
  results.forEach((r, w) => {
    if (r.code !== 0) problems.push(`worker ${w} failed: ${r.stderr.split("\n").filter((l) => l !== "" && !l.includes("ExperimentalWarning") && !l.includes("--trace-warnings")).slice(0, 3).join(" | ")}`);
    else all.push(...JSON.parse(r.stdout.trim().split("\n").pop()).map((x) => ({ ...x, worker: w })));
  });
  const stores = main.sqliteStores(open(path));
  const count = (status) => all.filter((x) => x.status === status).length;
  // every stored event was appended by exactly one accepted command, decided at the version the stream then had
  const stream = await stores.events.load("race");
  const stored = plainEvents(stream.events);
  let at = 0;
  for (const a of all.filter((x) => x.status === "accepted").sort((x, y) => x.version - y.version)) {
    if (a.version - a.events.length !== at) problems.push(`an accepted command ends at version ${a.version} with ${a.events.length} events, but the one before ends at ${at}`);
    else if (!same(stored.slice(at, a.version), a.events)) problems.push(`the events stored at ${at}..${a.version} are not the accepted command's`);
    at = a.version;
  }
  if (at !== stream.version) problems.push(`the accepted commands account for ${at} events, the stream has ${stream.version}`);
  if (stream.version !== stream.events.length) problems.push("the version is not the number of events");
  for (const x of all) if (x.status !== undefined && !["accepted", "rejected", "conflict"].includes(x.status)) problems.push(`a command returned ${JSON.stringify(x)}`);
  const changes = (await stores.events.changesSince(0)).filter((c) => c.aggregateId === "race");
  if (changes.length !== count("accepted")) problems.push(`${count("accepted")} accepted commands, ${changes.length} appends listed`);
  // (whether a race took place - conflicts, several winners - is for the caller to require: it depends on the domain)
  // one command id sent by every process: applied once
  const sameId = all.filter((x) => x.same !== undefined);
  const applied = sameId.filter((x) => x.same === "accepted");
  const once = await stores.events.load("same");
  if (applied.length !== 1) problems.push(`the command sent by ${WORKERS} processes with one id was accepted ${applied.length} times: ${JSON.stringify(sameId.map((x) => x.same))}`);
  else if (!same(plainEvents(once.events), applied[0].events)) problems.push("the stream of the command sent with one id is not that command's events");
  if (sameId.some((x) => !["accepted", "duplicate", "rejected", "conflict"].includes(x.same))) problems.push(`one id: ${JSON.stringify(sameId.map((x) => x.same))}`);
  // the read models are projections of a prefix; caught up, of the whole stream
  if (names.length > 0) {
    const { Projector } = await load("application", "read_models.js");
    for (const id of ["race", "same"]) {
      const before = await readModelsOf(stores, id);
      const version = (await stores.events.load(id)).version;
      for (const name of names) if (before[name].position > version) problems.push(`read model ${name} of ${id} is ahead of the stream`);
      await new Projector(stores.events, stores.readModels).catchUp(id);
      const want = await projected(stores, id);
      const got = await readModelsOf(stores, id);
      if (!same(got, want)) problems.push(`read models of ${id} after catching up: ${JSON.stringify(got)}, a projection of the stream is ${JSON.stringify(want)}`);
    }
  }
  console.log(JSON.stringify({ ok: problems.length === 0, problems: problems.slice(0, 10), workers: WORKERS, commands: all.length - sameId.length, accepted: count("accepted"), rejected: count("rejected"), conflict: count("conflict"), version: stream.version, oneId: sameId.map((x) => x.same).sort() }));
  process.exit(0);
}

// ---------------------------------------------------------------- crash
/** The commands of the crash test: the distinct commands, in turn. */
const SCRIPT_MAX = 14;
const id = "crash";
const scriptOf = () => Array.from({ length: SCRIPT_MAX }, (_, i) => commands()[i % commands().length]);

/** A handle that kills the process before its `killAt`-th statement (0: never). */
function killing(db, killAt, counter) {
  const tick = () => {
    counter.n++;
    if (counter.n === killAt) {
      process.kill(process.pid, "SIGKILL");
      pause(60000); // the signal ends the process; nothing more is executed
    }
  };
  return {
    exec: (sql) => (tick(), db.exec(sql)),
    prepare: (sql) => {
      const st = db.prepare(sql);
      return { run: (...p) => (tick(), st.run(...p)), get: (...p) => (tick(), st.get(...p)), all: (...p) => (tick(), st.all(...p)) };
    },
  };
}

if (mode === "worker-crash") {
  const [path, killAt, start] = rest;
  const counter = { n: 0 };
  const stores = main.sqliteStores(killing(open(path), Number(killAt), counter));
  const controller = controllerOf(stores);
  const script = scriptOf();
  for (let i = Number(start); i < script.length; i++) {
    const vm = await controller.dispatch(script[i].useCase, { ...script[i].request, [fx.idField]: id, [fx.commandIdField]: `c${i}` });
    // a line per finished command: what the client of this process knows
    console.log(JSON.stringify({ done: i, status: vm.status }));
  }
  console.log(JSON.stringify({ statements: counter.n }));
  process.exit(0);
}

if (mode === "crash") {
  const problems = [];
  const run = (path, killAt, start) => {
    const r = spawnSync(process.execPath, [self, "worker-crash", dist, fixturesPath, path, String(killAt), String(start)], { encoding: "utf8" });
    const lines = r.stdout.trim() === "" ? [] : r.stdout.trim().split("\n").map((l) => JSON.parse(l));
    return { killed: r.signal === "SIGKILL", code: r.status, done: lines.filter((l) => l.done !== undefined), statements: lines.find((l) => l.statements !== undefined)?.statements, stderr: r.stderr };
  };
  const state = async (path) => {
    const db = open(path);
    const stores = main.sqliteStores(db);
    const stream = await stores.events.load(id);
    const out = { version: stream.version, events: plainEvents(stream.events), readModels: names.length > 0 ? await readModelsOf(stores, id) : {}, projected: await projected(stores, id) };
    // the rows themselves: every append has all its events, and nothing else is stored
    const appends = db.prepare("SELECT from_version, event_count, command_id FROM domainc_appends WHERE aggregate_id = ? ORDER BY sequence").all(id);
    let at = 0;
    out.tiled = true;
    for (const a of appends) {
      if (Number(a.from_version) !== at) out.tiled = false;
      at += Number(a.event_count);
    }
    if (at !== Number(db.prepare("SELECT COUNT(*) AS n FROM domainc_events WHERE aggregate_id = ?").get(id).n)) out.tiled = false;
    out.commandIds = appends.map((a) => a.command_id);
    db.close();
    return out;
  };
  // the run nobody interrupts: what every interrupted run must end as
  const refPath = tmp();
  const ref = run(refPath, 0, 0);
  if (ref.code !== 0 || ref.statements === undefined) {
    console.log(JSON.stringify({ ok: false, problems: [`the uninterrupted run failed: ${ref.stderr.slice(0, 300)}`] }));
    process.exit(0);
  }
  const want = await state(refPath);
  // the states the stores go through: after each command, the version and the read models
  const boundaries = [{ version: 0 }];
  {
    const path = tmp();
    const stores = main.sqliteStores(open(path));
    const controller = controllerOf(stores);
    const script = scriptOf();
    for (let i = 0; i < script.length; i++) {
      await controller.dispatch(script[i].useCase, { ...script[i].request, [fx.idField]: id, [fx.commandIdField]: `c${i}` });
      boundaries.push({ version: (await stores.events.load(id)).version, readModels: names.length > 0 ? await readModelsOf(stores, id) : {} });
    }
  }
  const accepted = ref.done.filter((d) => d.status === "accepted").length;
  if (accepted < 3) problems.push(`the script accepts only ${accepted} commands`);
  let killedRuns = 0;
  let midCommand = 0;
  for (let k = 1; k <= ref.statements; k++) {
    const path = tmp();
    const first = run(path, k, 0);
    if (!first.killed) {
      problems.push(`kill point ${k}: the process was not killed (code ${first.code}) ${first.stderr.slice(0, 200)}`);
      continue;
    }
    killedRuns++;
    const next = first.done.length; // the command in flight when the process stopped
    // tables may not exist yet when the process stopped while creating them: opening creates them
    const mid = await state(path);
    const before = boundaries[next];
    const after = boundaries[Math.min(next + 1, boundaries.length - 1)];
    const where = `kill point ${k} (command ${next} in flight)`;
    if (mid.version !== before.version && mid.version !== after.version) problems.push(`${where}: the stream is at ${mid.version}; the command in flight is either applied (${after.version}) or not (${before.version})`);
    if (!same(mid.events, want.events.slice(0, mid.version))) problems.push(`${where}: the stored events are not a prefix of the uninterrupted run's`);
    if (!mid.tiled) problems.push(`${where}: an append is stored without all of its events, or events without their append`);
    if (mid.version !== before.version) midCommand++;
    for (const name of names) {
      const got = mid.readModels[name];
      // a read model is the projection of a prefix that some command ended at
      const b = boundaries.find((x) => x.readModels !== undefined && x.readModels[name].position === got.position);
      if (got.position > mid.version) problems.push(`${where}: read model ${name} is ahead of the stream`);
      else if (got.position !== 0 && (b === undefined || !same(b.readModels[name], got))) problems.push(`${where}: read model ${name} at position ${got.position} is not the projection of that prefix`);
    }
    // a new process carries on: it sends the command in flight again, with its id
    const second = run(path, 0, next);
    if (second.code !== 0) {
      problems.push(`${where}: the process started afterwards failed: ${second.stderr.slice(0, 200)}`);
      continue;
    }
    const end = await state(path);
    if (!same(end.events, want.events)) problems.push(`${where}: after carrying on, the stream differs from the uninterrupted run's`);
    if (!same(end.readModels, want.readModels) || !same(end.readModels, end.projected)) problems.push(`${where}: after carrying on, the read models differ from the uninterrupted run's`);
    if (!same(end.commandIds, want.commandIds) || !end.tiled) problems.push(`${where}: after carrying on, the recorded appends differ from the uninterrupted run's`);
    second.done.forEach((d) => {
      const r = ref.done[d.done].status;
      const ok = d.status === r || (d.done === next && r === "accepted" && d.status === "duplicate");
      if (!ok) problems.push(`${where}: command ${d.done} returned ${d.status}, the uninterrupted run ${r}`);
    });
  }
  // (without read models a command executes nothing after its commit: there is no such point)
  if (midCommand === 0 && names.length > 0) problems.push("no kill point fell after a commit (the test did not stop a process between a commit and its reply)");
  console.log(JSON.stringify({ ok: problems.length === 0, problems: problems.slice(0, 10), commands: ref.done.length, accepted, statements: ref.statements, killedRuns, appliedButNotReplied: midCommand }));
  process.exit(0);
}

// ---------------------------------------------------------------- rebuild
if (mode === "rebuild") {
  const problems = [];
  const path = tmp();
  const db = open(path);
  const stores = main.sqliteStores(db);
  if (names.length === 0) {
    console.log(JSON.stringify({ ok: true, problems: [], aggregates: 0 }));
    process.exit(0);
  }
  const { Projector } = await load("application", "read_models.js");
  const controller = controllerOf(stores);
  const projector = new Projector(stores.events, stores.readModels);
  const script = scriptOf();
  for (const a of ["x", "y"]) for (let i = 0; i < script.length; i++) await controller.dispatch(script[i].useCase, { ...script[i].request, [fx.idField]: a, [fx.commandIdField]: `c${i}` });
  const sound = { x: await readModelsOf(stores, "x"), y: await readModelsOf(stores, "y") };
  const version = (await stores.events.load("x")).version;
  if (version === 0 || !same(sound.x, await projected(stores, "x"))) problems.push("before the damage the read models are not the projection of the stream");
  // damage, behind the back of the gateways: x claims a position it never reached, y cannot be read at all
  db.prepare("UPDATE domainc_read_models SET position = position + 5 WHERE aggregate_id = ?").run("x");
  db.prepare("UPDATE domainc_read_models SET data = ? WHERE aggregate_id = ?").run("{ not json", "y");
  if (same(await readModelsOf(stores, "x"), sound.x)) problems.push("the damage to x was not stored");
  // catching up trusts the position: it reports x as current and leaves it damaged
  if (!(await projector.catchUp("x")) || same(await readModelsOf(stores, "x"), sound.x)) problems.push("catching up repaired x (it is expected not to)");
  let unreadable = false;
  try {
    await readModelsOf(stores, "y");
  } catch {
    unreadable = true;
  }
  if (!unreadable) problems.push("the damaged row of y could be read");
  // rebuild x: the projection again; y is untouched
  if (!(await projector.rebuild("x")) || !same(await readModelsOf(stores, "x"), sound.x)) problems.push("after rebuilding x its read models are not the projection of its stream");
  // rebuild everything: also the row that cannot be read (it is deleted without being read)
  const all = await projector.rebuildAll();
  if (all.aggregates !== 2 || !all.current) problems.push(`rebuildAll returned ${JSON.stringify(all)}`);
  for (const a of ["x", "y"]) {
    const got = await readModelsOf(stores, a);
    if (!same(got, sound[a]) || !same(got, await projected(stores, a))) problems.push(`after rebuildAll the read models of ${a} are not the projection of its stream`);
  }
  // the stream was never touched, and another connection sees the rebuilt read models
  if ((await stores.events.load("x")).version !== version) problems.push("the stream changed");
  db.close();
  const again = main.sqliteStores(open(path));
  for (const a of ["x", "y"]) if (!same(await readModelsOf(again, a), sound[a])) problems.push(`another connection does not see the rebuilt read models of ${a}`);
  console.log(JSON.stringify({ ok: problems.length === 0, problems: problems.slice(0, 10), aggregates: all.aggregates, version }));
  process.exit(0);
}

throw new Error("usage: sqlite_processes.mjs race|crash|rebuild <dist> <fixtures>");
