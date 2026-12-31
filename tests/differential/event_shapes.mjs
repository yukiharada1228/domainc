// ADR-0062: stored events read by a layer whose event type has changed. The
// e2e test generates a layer from the first version of a small account spec
// and from each changed version, and runs this on one SQLite file:
//
// usage: event_shapes.mjs <dist of a layer> <db> write|legacy|forget|recorded|open|read
//   write   commands through the controller (a1: deposit 10, withdraw 3,
//           deposit 5; a2: deposit 7, close; a3: deposit 4)
//   legacy  rewrites every stored event in the value format of the fixtures
//           without a version (version 1: how layers before ADR-0062 stored
//           events), with this layer's domain module
//   forget  drops the table of event schema fingerprints and the one of the
//           schema of events stored without one, as in a file of a layer
//           before them (ADR-0062, ADR-0065)
//   recorded prints the event schema recorded for the events stored without
//           one ({"recorded": n}, null: none; ADR-0065)
//   open    opens the stores and prints {"step": "open", "r": {"thrown": false}}
//           (or true, refused)
//   read    opens the stores (a layer that refuses the database prints
//           {"step": "open", "r": {"thrown": true}} and nothing more); per
//           aggregate the events as read; a deposit of 1; the read
//           model of every aggregate damaged (its position put 100 past the
//           stream, so that a rebuild shows: rebuilt or left as it was) and
//           queried; every read model rebuilt; the query per aggregate. After
//           the events: what checkStoredEvents finds (with the schema of the
//           events stored without one: ADR-0065), and that it refuses an
//           event store without changesSince
// Prints one JSON line per step; a step that throws prints {"thrown": true}
// (the message goes to stderr: it differs between the languages).
import { pathToFileURL } from "node:url";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

const [dist, path, phase] = process.argv.slice(2);
const load = (...p) => import(pathToFileURL(join(dist, ...p)).href);
const main = await load("main.js");
const schema = await load("adapters", "schema.js");
const { fromPlain, toPlain } = await load("adapters", "plain_json.js");
const domain = await load("domain", "acct.js");
const { Projector } = await load("application", "read_models.js");
const db = new DatabaseSync(path, { timeout: 30000 });
const out = (v) => console.log(JSON.stringify(v));
const attempt = async (f) => {
  try {
    return await f();
  } catch (e) {
    console.error(String(e?.message ?? e));
    return { thrown: true };
  }
};
const ids = ["a1", "a2", "a3"];

if (phase === "legacy") {
  const rows = db.prepare("SELECT aggregate_id, version, data FROM domainc_events ORDER BY aggregate_id, version").all();
  for (const r of rows) {
    const stored = JSON.parse(r.data);
    if (stored === null || typeof stored !== "object" || stored.v !== 2) throw new Error(`not a version 2 event: ${r.data}`);
    const parsed = fromPlain(schema.event, stored.event);
    if (!parsed.ok) throw new Error(parsed.message);
    db.prepare("UPDATE domainc_events SET data = ? WHERE aggregate_id = ? AND version = ?").run(JSON.stringify(domain.encodeEvent(parsed.value)), r.aggregate_id, r.version);
  }
  out({ legacy: rows.length });
} else if (phase === "forget") {
  db.exec("DROP TABLE IF EXISTS domainc_event_schemas");
  db.exec("DROP TABLE IF EXISTS domainc_legacy_event_schema");
  out({ forget: true });
} else if (phase === "recorded") {
  const table = db.prepare("SELECT name FROM sqlite_master WHERE type = 'table' AND name = 'domainc_legacy_event_schema'").get();
  const row = table === undefined ? undefined : db.prepare("SELECT schema FROM domainc_legacy_event_schema WHERE id = 1").get();
  out({ recorded: row === undefined ? null : Number(row.schema) });
} else {
  let stores;
  try {
    stores = main.sqliteStores(db);
  } catch (e) {
    console.error(String(e?.message ?? e));
    out({ step: "open", r: { thrown: true } });
    db.close();
    process.exit(0);
  }
  if (phase === "open") {
    out({ step: "open", r: { thrown: false } });
    db.close();
    process.exit(0);
  }
  const c = main.createController(stores.events, stores.readModels);
  let n = 0;
  const cmd = (id, op, amount) => c.dispatch("execute", { aggregateId: id, commandId: `${phase}-${n++}`, command: { op, amount } });
  if (phase === "write") {
    for (const [id, op, a] of [["a1", "deposit", 10], ["a1", "withdraw", 3], ["a1", "deposit", 5], ["a2", "deposit", 7], ["a2", "close", 0], ["a3", "deposit", 4]])
      out({ step: "command", id, status: (await attempt(() => cmd(id, op, a))).status ?? "thrown" });
  } else {
    for (const id of ids) out({ step: "events", id, r: await attempt(async () => (await stores.events.load(id)).events.map((e) => toPlain(schema.event, e))) });
    // ADR-0062: the check of every stored event (the reasons go to stderr: they differ between the languages)
    out({
      step: "check",
      r: await attempt(async () => {
        // ADR-0065: the schema of the events stored without one (layers declaring event schemas)
        const c = await main.checkStoredEvents(stores.events, stores.legacyEventSchema);
        for (const u of c.unreadable) console.error(`${u.aggregateId}: ${u.reason}`);
        const legacy = c.legacyEventSchema === undefined ? null : { schema: c.legacyEventSchema.schema, decided: c.legacyEventSchema.decided };
        return { aggregates: c.aggregates, unreadable: c.unreadable.map((u) => u.aggregateId), legacy };
      }),
    });
    const withoutChanges = await attempt(async () => main.checkStoredEvents({ load: (id) => stores.events.load(id), append: async () => { throw new Error("not used"); } }));
    out({ step: "checkWithoutChanges", r: withoutChanges.thrown ? withoutChanges : { thrown: false } });
    for (const id of ids) {
      const r = await attempt(() => cmd(id, "deposit", 1));
      out({ step: "deposit", id, r: r.thrown ? r : { status: r.status } });
    }
    for (const id of ids) {
      const stored = await stores.readModels.acct.load(id);
      const snapshot = stored.snapshot;
      if (snapshot !== undefined && !(await stores.readModels.acct.save(id, stored.generation, snapshot.position, { model: snapshot.model, position: snapshot.position + 100 })))
        throw new Error(`could not damage the read model of ${id}`);
    }
    for (const id of ids) {
      const r = await attempt(() => c.dispatch("balanceOf", { aggregateId: id }));
      out({ step: "held", id, r: r.thrown ? r : { status: r.status, position: r.position, result: r.result } });
    }
    const rb = await attempt(() => new Projector(stores.events, stores.readModels).rebuildAll());
    out({ step: "rebuild", r: rb.thrown ? rb : { aggregates: rb.aggregates, current: rb.current } });
    for (const id of ids) {
      const r = await attempt(() => c.dispatch("balanceOf", { aggregateId: id }));
      out({ step: "query", id, r: r.thrown ? r : { status: r.status, position: r.position, result: r.result } });
    }
  }
}
db.close();
