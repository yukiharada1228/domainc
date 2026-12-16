// Runs domainc testgen fixtures against a generated module.
// Usage: node fixture_runner.mjs <module.js> <fixtures.json>
// Checks: expected value (Lean reference), determinism, input not mutated,
// Nat outputs non-negative. Prints {"total": n, "failures": [...]}.
import { pathToFileURL } from "node:url";
import { readFileSync } from "node:fs";

const mod = await import(pathToFileURL(process.argv[2]).href);
const fx = JSON.parse(readFileSync(process.argv[3], "utf8"));
const failures = [];
const canon = (v) => JSON.stringify(v, Object.keys(flatKeys(v)).sort());
function flatKeys(v, acc = {}) {
  if (v && typeof v === "object") for (const [k, x] of Object.entries(v)) { acc[k] = 1; flatKeys(x, acc); }
  return acc;
}
function natsNonNegative(v) {
  if (Array.isArray(v)) return v.every(natsNonNegative);
  if (v && typeof v === "object") {
    if (Object.prototype.hasOwnProperty.call(v, "$nat")) return /^(0|[1-9][0-9]*)$/.test(v.$nat);
    return Object.values(v).every(natsNonNegative);
  }
  return true;
}
for (const c of fx.cases) {
  if (fx.kind === "ir") {
    const dec = mod[`decode_${c.fn}_arg`](c.arg);
    if (dec._tag !== "Ok") { failures.push({ case: c, why: "decoder rejected a generated input" }); continue; }
    const before = JSON.stringify(c.arg);
    const r1 = mod[`encode_${c.fn}_result`](mod[c.fn](dec.value));
    const r2 = mod[`encode_${c.fn}_result`](mod[c.fn](dec.value));
    if (JSON.stringify(c.arg) !== before) failures.push({ case: c, why: "input mutated" });
    if (canon(r1) !== canon(r2)) failures.push({ case: c, why: "non-deterministic" });
    if (canon(r1) !== canon(c.expected)) failures.push({ case: c, why: "differs from Lean", got: r1 });
    if (!natsNonNegative(r1)) failures.push({ case: c, why: "negative Nat in output" });
  } else {
    const r = mod.step(c.state, c.command);
    const got = r._tag === "Ok" ? { ok: r.value } : { error: r.error };
    if (canon(got) !== canon(c.expected)) failures.push({ case: c, why: "step differs", got });
    if (fx.hasEvents && typeof mod.events !== "function") { failures.push({ case: c, why: "module exports no events()" }); continue; }
    const evs = typeof mod.events === "function" ? [...mod.events(c.state, c.command)] : [];
    if (JSON.stringify(evs) !== JSON.stringify(c.events)) failures.push({ case: c, why: "events differ", got: evs });
  }
}
process.stdout.write(JSON.stringify({ total: fx.cases.length, failures }) + "\n");
