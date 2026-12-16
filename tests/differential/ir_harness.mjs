// Generic differential harness for IR-generated modules.
// Usage: node ir_harness.mjs <module.js> <cases.json>
// cases: [{ "fn": "Domain_Account_withdraw", "arg": <json> }, ...]
// Prints [{ "result": <json> } | { "rejected": "<reason>" }, ...]
import { pathToFileURL } from "node:url";
import { readFileSync } from "node:fs";

const mod = await import(pathToFileURL(process.argv[2]).href);
const cases = JSON.parse(readFileSync(process.argv[3], "utf8"));
const out = [];
for (const c of cases) {
  const decoded = mod[`decode_${c.fn}_arg`](c.arg);
  if (decoded._tag === "Error") { out.push({ rejected: decoded.error }); continue; }
  const frozenArg = JSON.stringify(c.arg);
  const r = mod[c.fn](decoded.value);
  if (JSON.stringify(c.arg) !== frozenArg) throw new Error("input mutated");
  out.push({ result: mod[`encode_${c.fn}_result`](r) });
}
process.stdout.write(JSON.stringify(out) + "\n");
