// Runs the conformance kit of a compiled clean-architecture output
// (conformance/adapter_conformance.js, ADR-0056) on the traces of the runtime
// model (ADR-0050): on the layout's own in-memory stores, or on a subject of
// a module of adapters (the mutants of adapter_mutants.mjs, the SQLite
// adapters). What the kit replays and checks is described in the kit.
//
// usage: runtime_conformance.mjs <dir of the compiled output> <stem>.runtime.fixtures.json [<module of subjects> <subject> [fingerprints|legacy]]
//   fingerprints: only the check of the event schema fingerprints (ADR-0062)
//   legacy: only the check of the schema of events stored without one (ADR-0065)
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { join, resolve } from "node:path";

const [dir, fixturesPath, subjectsPath, subjectName, only] = process.argv.slice(2);
const load = (...p) => import(pathToFileURL(join(dir, ...p)).href);
const kit = await load("conformance", "adapter_conformance.js");
const fx = JSON.parse(readFileSync(fixturesPath, "utf8"));
let subject = kit.inMemory;
if (subjectsPath !== undefined) {
  const subjects = await (await import(pathToFileURL(resolve(subjectsPath)).href)).subjects(kit, load);
  subject = subjects[subjectName];
  if (subject === undefined) throw new Error(`no subject ${subjectName}; there are: ${Object.keys(subjects).join(", ")}`);
}
if (only === "fingerprints" || only === "legacy") {
  const c = only === "fingerprints" ? await kit.checkEventSchemaFingerprints(subject) : await kit.checkLegacyEventSchema(subject);
  if (c.status === "failed") console.error(c.detail);
  console.log(JSON.stringify({ ok: c.status === "passed", checks: { [c.id]: c.status } }));
  process.exit(0);
}
const report = await kit.checkAdapters(fx, subject);
for (const m of report.messages) console.error(m);
const status = (id) => report.checks.find((c) => c.id === id);
const sorted = (o) => Object.fromEntries(Object.keys(o).sort().map((k) => [k, o[k]]));
console.log(
  JSON.stringify({
    ok: report.ok,
    traces: report.traces,
    steps: report.steps,
    failures: report.failures,
    outcomes: sorted(report.outcomes),
    checks: Object.fromEntries(report.checks.map((c) => [c.id, c.status])),
    // the two checks of the generated layers, as before the kit
    withoutCommandIds: status("layers.commandIdNeedsSupport")?.status === "passed" ? "refused with an id, works without" : "WRONG",
    dispatcherCheck: status("layers.dispatcher") === undefined ? "not checked" : status("layers.dispatcher").status === "passed" ? "ok" : status("layers.dispatcher").detail,
  }),
);
