// Generic differential harness for generated finite machines.
// Usage: node machine_harness.mjs <module.js> <StateTypeName> <CommandTypeName>
// Prints [{state, command, result: {ok|error}, events: [...]}, ...]
import { pathToFileURL } from "node:url";

const [, , path, S, C] = process.argv;
const mod = await import(pathToFileURL(path).href);
const rows = [];
for (const state of mod[`all${S}s`]) {
  for (const command of mod[`all${C}s`]) {
    const r1 = mod.step(state, command);
    const r2 = mod.step(state, command);
    if (JSON.stringify(r1) !== JSON.stringify(r2)) throw new Error("non-deterministic step");
    const result = r1._tag === "Ok" ? { ok: r1.value } : { error: r1.error };
    const events = typeof mod.events === "function" ? [...mod.events(state, command)] : [];
    if (r1._tag !== "Ok" && events.length > 0) throw new Error("failing step emits events");
    rows.push({ state, command, result, events });
  }
}
process.stdout.write(JSON.stringify(rows) + "\n");
