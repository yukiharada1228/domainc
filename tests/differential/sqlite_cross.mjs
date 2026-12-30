// One database file used by the TypeScript layout and by the Python layout
// (ADR-0057: the tables and the stored values are the same for both). This
// runs a part of a scenario on the generated SQLite gateways over a given
// file, through the controller, and prints every view model as canonical
// JSON; sqlite_cross.py does the same on the Python layout. A test runs one
// part with one language and the next part with the other, on the same file,
// and compares the output with a run in one language only.
//
// usage: sqlite_cross.mjs <dist> <fixtures> <scenario.json> <db> <from> <to> <resend 0|1> <finish 0|1>
//   steps [from, to) of the scenario are executed; commands carry the id c<index>
//   resend: before that, every command before `from` is sent again with its id
//   finish: afterwards the queries are asked, every read model is rebuilt, the
//           stores and the rows of the tables are printed, the queries are asked again
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

const [dist, fixturesPath, scenarioPath, path, from, to, resend, finish] = process.argv.slice(2);
const load = (...p) => import(pathToFileURL(join(dist, ...p)).href);
const main = await load("main.js");
const schema = await load("adapters", "schema.js");
const { toPlain } = await load("adapters", "plain_json.js");
const fx = JSON.parse(readFileSync(fixturesPath, "utf8"));
// steps that are not requests (ADR-0067: { "sagaChanges": true }) are left out
const steps = JSON.parse(readFileSync(scenarioPath, "utf8")).filter((step) => "useCase" in step);
const names = fx.readModels;
const commands = new Set(fx.traces.flatMap((t) => t.steps).filter((s) => s.op === "command").map((s) => s.useCase));
const canonical = (v) =>
  Array.isArray(v) ? v.map(canonical) : v !== null && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, canonical(v[k])])) : v;
const print = (v) => console.log(JSON.stringify(canonical(v)));

const db = new DatabaseSync(path, { timeout: 30000 });
const stores = main.sqliteStores(db);
const controller = names.length > 0 ? main.createController(stores.events, stores.readModels) : main.createController(stores.events);
const send = (i) => {
  const step = steps[i];
  // (a request that is not an object is passed as it is: the controller refuses it)
  const record = step.request !== null && typeof step.request === "object" && !Array.isArray(step.request);
  const request = commands.has(step.useCase) && record ? { ...step.request, [fx.commandIdField]: `c${i}` } : step.request;
  return controller.dispatch(step.useCase, request);
};
const queries = async (when) => {
  for (let i = 0; i < steps.length; i++) if (!commands.has(steps[i].useCase)) print({ query: i, when, answer: await send(i) });
};

if (resend === "1") for (let i = 0; i < Number(from); i++) if (commands.has(steps[i].useCase)) print({ resent: i, answer: await send(i) });
for (let i = Number(from); i < Number(to); i++) print({ step: i, answer: await send(i) });
if (finish === "1") {
  await queries("before the rebuild");
  if (names.length > 0) {
    const { Projector } = await load("application", "read_models.js");
    print({ rebuildAll: await new Projector(stores.events, stores.readModels).rebuildAll() });
  }
  const ids = [...new Set((await stores.events.changesSince(0)).map((c) => c.aggregateId))];
  for (const id of ids) {
    const stream = await stores.events.load(id);
    const readModels = {};
    for (const name of names) {
      const s = await stores.readModels[name].load(id);
      readModels[name] = { generation: s.generation, position: s.snapshot?.position ?? 0, model: s.snapshot === undefined ? null : toPlain(schema.readModels[name], s.snapshot.model) };
    }
    print({ aggregate: id, version: stream.version, events: stream.events.map((e) => toPlain(schema.event, e)), readModels });
  }
  // the rows themselves, the stored values parsed (the text of a value may differ between the languages)
  const all = (sql) => db.prepare(sql).all().map((r) => Object.fromEntries(Object.entries(r).map(([k, v]) => [k, k === "data" ? JSON.parse(v) : typeof v === "bigint" ? Number(v) : v])));
  print({
    rows: {
      appends: all("SELECT sequence, aggregate_id, from_version, event_count, command_id FROM domainc_appends ORDER BY sequence"),
      events: all("SELECT aggregate_id, version, data FROM domainc_events ORDER BY aggregate_id, version"),
      readModels: all("SELECT name, aggregate_id, position, data FROM domainc_read_models ORDER BY name, aggregate_id"),
      generations: all("SELECT name, aggregate_id, generation FROM domainc_read_model_generations ORDER BY name, aggregate_id"),
    },
  });
  await queries("after the rebuild");
}
db.close();
