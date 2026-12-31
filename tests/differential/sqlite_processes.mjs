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
//                             (crash-rebuild: only the k inside the rebuild
//                             that ends the run)
//
//   rebuild <dist> <fixtures> the rows of the read models are damaged with SQL
//                             (a wrong position; data that cannot be read),
//                             then rebuilt (ADR-0058)
//
//   stale <dist> <fixtures>   a process reads a damaged read model and stops
//                             before saving; another process rebuilds the
//                             read model and appends; the first carries on:
//                             its save is refused (ADR-0059)
//
//   legacy <dist> <fixtures>  a database file as the layers left it before
//                             generations (ADR-0059) is opened and used
//
// All print one JSON line: { ok, problems: [...], ... }.
// (worker-race / worker-crash / worker-stale are the child processes.)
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
    const s = (await stores.readModels[name].load(id)).snapshot;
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
      const p = (await stores.readModels[name].load("race")).snapshot?.position ?? 0;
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
  // ... and, after the commands, a rebuild (ADR-0059: a discard is two writes)
  console.log(JSON.stringify({ rebuildAt: counter.n }));
  if (names.length > 0) await new (await load("application", "read_models.js")).Projector(stores.events, stores.readModels).rebuild(id);
  console.log(JSON.stringify({ statements: counter.n }));
  process.exit(0);
}

// crash-rebuild: only the kill points inside the rebuild (to try a mutation of the discard without the whole run)
if (mode === "crash" || mode === "crash-rebuild") {
  const problems = [];
  const run = (path, killAt, start) => {
    const r = spawnSync(process.execPath, [self, "worker-crash", dist, fixturesPath, path, String(killAt), String(start)], { encoding: "utf8" });
    const lines = r.stdout.trim() === "" ? [] : r.stdout.trim().split("\n").map((l) => JSON.parse(l));
    return { killed: r.signal === "SIGKILL", code: r.status, done: lines.filter((l) => l.done !== undefined), statements: lines.find((l) => l.statements !== undefined)?.statements, rebuildAt: lines.find((l) => l.rebuildAt !== undefined)?.rebuildAt, stderr: r.stderr };
  };
  const state = async (path) => {
    const db = open(path);
    const stores = main.sqliteStores(db);
    const stream = await stores.events.load(id);
    const out = { version: stream.version, events: plainEvents(stream.events), readModels: names.length > 0 ? await readModelsOf(stores, id) : {}, projected: await projected(stores, id) };
    out.generations = {};
    for (const name of names) out.generations[name] = (await stores.readModels[name].load(id)).generation;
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
  let inRebuild = 0;
  for (let k = mode === "crash" ? 1 : ref.rebuildAt + 1; k <= ref.statements; k++) {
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
      // stopped in the rebuild (every command was answered): a read model that is
      // no longer at the end of the stream was discarded, and is in a new generation
      if (next === boundaries.length - 1) {
        if (got.position !== mid.version) inRebuild++;
        if (got.position !== mid.version && mid.generations[name] === 0) problems.push(`${where}: read model ${name} was removed without a new generation`);
        if (mid.generations[name] > 1) problems.push(`${where}: read model ${name} is in generation ${mid.generations[name]} after one discard`);
      } else if (mid.generations[name] !== 0) problems.push(`${where}: read model ${name} is in generation ${mid.generations[name]} before any discard`);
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
  if (mode === "crash" && midCommand === 0 && names.length > 0) problems.push("no kill point fell after a commit (the test did not stop a process between a commit and its reply)");
  if (inRebuild === 0 && names.length > 0) problems.push("no kill point fell between the discard and the save of the rebuild");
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

// ---------------------------------------------------------------- stale (ADR-0059)
if (mode === "worker-stale") {
  const [path, ready, go] = rest;
  const stores = main.sqliteStores(open(path));
  const { Projector } = await load("application", "read_models.js");
  // a call in flight: it has read the read models and has not saved yet
  const held = {};
  for (const name of names) held[name] = await stores.readModels[name].load("x");
  writeFileSync(ready, "");
  while (!existsSync(go)) pause(1);
  // it carries on: it reads the events as they now are, and saves on top of what it read then
  const proxy = Object.fromEntries(names.map((name) => [name, { load: async () => held[name], save: (a, g, p, sn) => stores.readModels[name].save(a, g, p, sn) }]));
  const current = await new Projector(stores.events, proxy).catchUp("x");
  console.log(JSON.stringify({ current, held: Object.fromEntries(names.map((n) => [n, { generation: held[n].generation, position: held[n].snapshot?.position ?? 0 }])) }));
  process.exit(0);
}

if (mode === "stale") {
  const problems = [];
  if (names.length === 0) {
    console.log(JSON.stringify({ ok: true, problems: [], damaged: 0 }));
    process.exit(0);
  }
  const script = scriptOf();
  // which command of the script is the last one accepted (it is kept for after the rebuild)
  const dry = main.createController();
  let lastOk = -1;
  for (let i = 0; i < script.length; i++) if ((await dry.dispatch(script[i].useCase, { ...script[i].request, [fx.idField]: "x", [fx.commandIdField]: `c${i}` })).status === "accepted") lastOk = i;
  const path = tmp();
  const db = open(path);
  const stores = main.sqliteStores(db);
  const { Projector } = await load("application", "read_models.js");
  const controller = controllerOf(stores);
  const projector = new Projector(stores.events, stores.readModels);
  const rows = () => Object.fromEntries(db.prepare("SELECT name, data FROM domainc_read_models WHERE aggregate_id = ?").all("x").map((r) => [r.name, r.data]));
  let early;
  for (let i = 0; i < lastOk; i++) {
    await controller.dispatch(script[i].useCase, { ...script[i].request, [fx.idField]: "x", [fx.commandIdField]: `c${i}` });
    if (early === undefined && Object.keys(rows()).length === names.length) early = rows();
  }
  const sound = await readModelsOf(stores, "x");
  const version = (await stores.events.load("x")).version;
  if (lastOk < 1 || version === 0 || early === undefined) problems.push("the script accepts too few commands for this test");
  // damage: an earlier model at the position of the end of the stream (the position a rebuild leaves)
  const damaged = names.filter((name) => early !== undefined && early[name] !== rows()[name]);
  for (const name of damaged) db.prepare("UPDATE domainc_read_models SET data = ? WHERE aggregate_id = ? AND name = ?").run(early[name], "x", name);
  if (damaged.length === 0 || same(await readModelsOf(stores, "x"), sound)) problems.push("no read model could be damaged (every earlier model equals the last)");
  // another process reads the damaged read models, and waits
  const ready = path + ".ready";
  const go = path + ".go";
  const child = new Promise((resolve) => {
    const c = spawn(process.execPath, [self, "worker-stale", dist, fixturesPath, path, ready, go], { stdio: ["ignore", "pipe", "pipe"] });
    let stdout = "";
    let stderr = "";
    c.stdout.on("data", (d) => (stdout += d));
    c.stderr.on("data", (d) => (stderr += d));
    c.on("close", (code) => resolve({ code, stdout, stderr }));
  });
  for (let waited = 0; !existsSync(ready) && waited < 60000; waited += 5) pause(5);
  if (!existsSync(ready)) problems.push("the other process did not start");
  // the rebuild: the projection again, at the position the damaged read models claimed
  if (!(await projector.rebuild("x")) || !same(await readModelsOf(stores, "x"), sound)) problems.push("after the rebuild the read models are not the projection of the stream");
  // an append the read models do not see yet (they are left to a dispatcher): the other process has events pending
  const last = script[lastOk];
  const vm = await main.createController(stores.events, stores.readModels, "deferred").dispatch(last.useCase, { ...last.request, [fx.idField]: "x", [fx.commandIdField]: `c${lastOk}` });
  const after = (await stores.events.load("x")).version;
  if (vm.status !== "accepted" || after <= version || !same(await readModelsOf(stores, "x"), sound)) problems.push(`the append after the rebuild: ${JSON.stringify(vm)}`);
  const generations = {};
  for (const name of names) generations[name] = (await stores.readModels[name].load("x")).generation;
  writeFileSync(go, "");
  const r = await child;
  let report;
  try {
    report = JSON.parse(r.stdout.trim().split("\n").pop());
  } catch {
    problems.push(`the other process failed: ${r.stderr.split("\n").filter((l) => l !== "" && !l.includes("ExperimentalWarning") && !l.includes("--trace-warnings")).slice(0, 3).join(" | ")}`);
  }
  if (report !== undefined) {
    // what it held was at the stored position (the position alone would let it save), in the generation before the rebuild
    for (const name of damaged) {
      if (report.held[name].position !== version) problems.push(`the other process held ${name} at ${report.held[name].position}, the read model is at ${version}: the position does not fit, the test shows nothing`);
      if (report.held[name].generation === generations[name]) problems.push(`the rebuild did not start a generation of ${name}`);
    }
    if (report.current !== false) problems.push("the other process saved what it read before the rebuild (its catch-up reports the read models as current)");
  }
  // nothing of the damaged snapshot is stored: the read models are what the rebuild left
  if (!same(await readModelsOf(stores, "x"), sound)) problems.push(`after the other process's save the read models are ${JSON.stringify(await readModelsOf(stores, "x"))}, the rebuild left ${JSON.stringify(sound)}`);
  // and a catch-up that reads again brings them to the end of the stream
  if (!(await projector.catchUp("x")) || !same(await readModelsOf(stores, "x"), await projected(stores, "x"))) problems.push("after catching up the read models are not the projection of the stream");
  for (const name of names) if ((await readModelsOf(stores, "x"))[name].position !== after) problems.push(`read model ${name} is not at the end of the stream`);
  console.log(JSON.stringify({ ok: problems.length === 0, problems: problems.slice(0, 10), damaged: damaged.length, version, after, generations }));
  process.exit(0);
}

// ---------------------------------------------------------------- legacy (ADR-0059)
// The tables as the layers created them before generations (ADR-0057).
const OLD_SCHEMA = `
CREATE TABLE IF NOT EXISTS domainc_appends (
  sequence INTEGER PRIMARY KEY AUTOINCREMENT,
  aggregate_id TEXT NOT NULL,
  from_version INTEGER NOT NULL,
  event_count INTEGER NOT NULL,
  command_id TEXT,
  UNIQUE (aggregate_id, command_id)
);
CREATE TABLE IF NOT EXISTS domainc_events (
  aggregate_id TEXT NOT NULL,
  version INTEGER NOT NULL,
  data TEXT NOT NULL,
  PRIMARY KEY (aggregate_id, version)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_read_models (
  name TEXT NOT NULL,
  aggregate_id TEXT NOT NULL,
  position INTEGER NOT NULL,
  data TEXT NOT NULL,
  PRIMARY KEY (name, aggregate_id)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_checkpoints (
  name TEXT PRIMARY KEY,
  sequence INTEGER NOT NULL
) WITHOUT ROWID;
`;

if (mode === "legacy") {
  const problems = [];
  const path = tmp();
  let db = open(path);
  const tables = () => db.prepare("SELECT name FROM sqlite_master WHERE type = 'table' AND name LIKE 'domainc!_%' ESCAPE '!' ORDER BY name").all().map((r) => r.name);
  // a file of before: the old tables, filled by commands; no table of generations
  db.exec(OLD_SCHEMA);
  let stores = main.sqliteStores(db);
  const script = scriptOf();
  const half = Math.floor(script.length / 2);
  for (const a of ["x", "y"]) for (let i = 0; i < half; i++) await controllerOf(stores).dispatch(script[i].useCase, { ...script[i].request, [fx.idField]: a, [fx.commandIdField]: `c${i}` });
  const before = { x: names.length > 0 ? await readModelsOf(stores, "x") : {}, y: names.length > 0 ? await readModelsOf(stores, "y") : {} };
  const version = (await stores.events.load("x")).version;
  db.exec("DROP TABLE domainc_read_model_generations");
  // nor of event schema fingerprints (ADR-0062: also later than the file)
  db.exec("DROP TABLE domainc_event_schemas");
  // nor of the schema of events stored without one (ADR-0065: also later than the file)
  db.exec("DROP TABLE domainc_legacy_event_schema");
  // nor of refusals (ADR-0067: also later than the file)
  db.exec("DROP TABLE domainc_refusals");
  // nor of saga ids and saga inputs (ADR-0067 stage 3c)
  db.exec("DROP TABLE domainc_saga_appends");
  db.exec("DROP TABLE domainc_saga_inputs");
  if (!same(tables(), ["domainc_appends", "domainc_checkpoints", "domainc_events", "domainc_read_models"])) problems.push(`the file of before has the tables ${JSON.stringify(tables())}`);
  db.close();
  // opened by this version: the table of generations is added, nothing else changes
  db = open(path);
  stores = main.sqliteStores(db);
  if (!tables().includes("domainc_read_model_generations")) problems.push("opening the file did not add the table of generations");
  if (!tables().includes("domainc_event_schemas")) problems.push("opening the file did not add the table of event schema fingerprints");
  if (!tables().includes("domainc_legacy_event_schema")) problems.push("opening the file did not add the table of the schema of events stored without one");
  if (!tables().includes("domainc_refusals")) problems.push("opening the file did not add the table of refusals");
  for (const t of ["domainc_saga_appends", "domainc_saga_inputs"]) if (!tables().includes(t)) problems.push(`opening the file did not add the table ${t}`);
  if ((await stores.events.load("x")).version !== version || version === 0) problems.push("the events of the file are not read");
  if (names.length > 0) {
    const { Projector } = await load("application", "read_models.js");
    const projector = new Projector(stores.events, stores.readModels);
    for (const a of ["x", "y"]) {
      if (!same(await readModelsOf(stores, a), before[a])) problems.push(`the read models of ${a} are not read as they were stored`);
      for (const name of names) if ((await stores.readModels[name].load(a)).generation !== 0) problems.push(`read model ${name} of ${a} is not in generation 0`);
    }
    // carrying on: commands save on top of the rows of before
    for (let i = half; i < script.length; i++) await controllerOf(stores).dispatch(script[i].useCase, { ...script[i].request, [fx.idField]: "x", [fx.commandIdField]: `c${i}` });
    if ((await stores.events.load("x")).version <= version) problems.push("no command was accepted after opening the file");
    if (!same(await readModelsOf(stores, "x"), await projected(stores, "x"))) problems.push("after more commands the read models of x are not the projection of its stream");
    // a rebuild starts generation 1; what was read in generation 0 is no longer saved
    const held = {};
    for (const name of names) held[name] = await stores.readModels[name].load("y");
    if (!(await projector.rebuild("y")) || !same(await readModelsOf(stores, "y"), before.y)) problems.push("after rebuilding y its read models are not the projection of its stream");
    for (const name of names) {
      if ((await stores.readModels[name].load("y")).generation !== 1) problems.push(`after a rebuild read model ${name} of y is not in generation 1`);
      const h = held[name];
      if (h.snapshot !== undefined && (await stores.readModels[name].save("y", h.generation, h.snapshot.position, h.snapshot))) problems.push(`a save of ${name} from before the rebuild was accepted`);
    }
    const all = await projector.rebuildAll();
    if (all.aggregates !== 2 || !all.current || !same(await readModelsOf(stores, "x"), await projected(stores, "x"))) problems.push(`rebuildAll on the file: ${JSON.stringify(all)}`);
  } else {
    for (let i = half; i < script.length; i++) await controllerOf(stores).dispatch(script[i].useCase, { ...script[i].request, [fx.idField]: "x", [fx.commandIdField]: `c${i}` });
    if ((await stores.events.load("x")).version <= version) problems.push("no command was accepted after opening the file");
  }
  console.log(JSON.stringify({ ok: problems.length === 0, problems: problems.slice(0, 10), version }));
  process.exit(0);
}

throw new Error("usage: sqlite_processes.mjs race|crash|rebuild|stale|legacy <dist> <fixtures>");
