// Evaluates the generated (compiled) Order step on all state x command pairs
// and prints one JSON array to stdout, in the same shape as the worker's
// "table" result. Usage: node order_harness.mjs <path-to-order.js>
import { pathToFileURL } from "node:url";

const mod = await import(pathToFileURL(process.argv[2]).href);
const rows = [];
for (const state of mod.allOrderStates) {
  for (const command of mod.allCommands) {
    const r1 = mod.step(state, command);
    const r2 = mod.step(state, command);
    if (JSON.stringify(r1) !== JSON.stringify(r2)) throw new Error("non-deterministic step");
    if (r1 === r2) throw new Error("step must return fresh values");
    const result = r1._tag === "Ok" ? { ok: r1.value } : { error: r1.error };
    rows.push({ state, command, result });
  }
}
process.stdout.write(JSON.stringify(rows) + "\n");
