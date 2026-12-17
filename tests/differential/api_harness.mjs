// Runs testgen IR fixtures through the positional API façade (#84) of the
// default and the verified TypeScript backends and compares both with the
// Lean reference. Usage: node api_harness.mjs <default.js> <verified.js> <fixtures.json>
// Prints {"total": n, "failures": [...]}.
import { pathToFileURL } from "node:url";
import { readFileSync } from "node:fs";

const D = await import(pathToFileURL(process.argv[2]).href);
const V = await import(pathToFileURL(process.argv[3]).href);
const fx = JSON.parse(readFileSync(process.argv[4], "utf8"));
const failures = [];
let total = 0;
function sortKeys(v) {
  if (typeof v === "bigint") return `${v}n`;
  if (Array.isArray(v)) return v.map(sortKeys);
  if (v && typeof v === "object") return Object.fromEntries(Object.keys(v).sort().map((k) => [k, sortKeys(v[k])]));
  return v;
}
const canon = (v) => JSON.stringify(sortKeys(v));
function unnest(v, n) {
  if (n === 0) return [];
  if (n === 1) return [v];
  return [v[0], ...unnest(v[1], n - 1)];
}
for (const c of fx.cases) {
  const api = D.domaincApi?.[c.fn];
  if (!api) continue;
  if (V.domaincApi?.[c.fn]?.fn !== api.fn) { failures.push({ case: c, why: "façade tables differ" }); continue; }
  total++;
  const dec = D[`decode_${c.fn}_arg`](c.arg);
  if (dec._tag !== "Ok") { failures.push({ case: c, why: "decoder rejected a generated input" }); continue; }
  const args = unnest(dec.value, api.arity);
  const before = canon(args);
  const r1 = D[`encode_${c.fn}_result`](typeof D[api.fn] === "function" ? D[api.fn](...args) : D[api.fn]);
  const r2 = D[`encode_${c.fn}_result`](typeof V[api.fn] === "function" ? V[api.fn](...args) : V[api.fn]);
  if (canon(args) !== before) failures.push({ case: c, why: "input mutated" });
  if (canon(r1) !== canon(c.expected)) failures.push({ case: c, why: "default façade differs from Lean", got: r1 });
  if (canon(r2) !== canon(c.expected)) failures.push({ case: c, why: "verified façade differs from Lean", got: r2 });
}
console.log(JSON.stringify({ total, failures: failures.slice(0, 5) }));
process.exit(failures.length === 0 && total > 0 ? 0 : 1);
