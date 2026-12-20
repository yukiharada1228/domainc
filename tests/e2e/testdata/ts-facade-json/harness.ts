// #165: TS façade JSON codecs against the fixtures, for both backends.
import * as D from "./gen/default/approval.js";
import * as V from "./gen/verified/approval.js";
declare const process: { argv: string[]; exit(n: number): never; getBuiltinModule(m: "fs"): { readFileSync(p: string, e: string): string } };
declare const console: { log(...a: unknown[]): void };
const fs = process.getBuiltinModule("fs");
const fx = JSON.parse(fs.readFileSync(process.argv[2] as string, "utf8")) as { cases: { fn: string; arg: unknown; expected: unknown }[] };
const canon = (v: unknown): unknown => Array.isArray(v) ? v.map(canon) : v && typeof v === "object" ? Object.fromEntries(Object.keys(v as object).sort().map((k) => [k, canon((v as Record<string, unknown>)[k])])) : v;
const big = (_: string, x: unknown) => (typeof x === "bigint" ? `${x}n` : x);
const same = (a: unknown, b: unknown) => JSON.stringify(canon(a), big) === JSON.stringify(canon(b), big);
const get = <T>(r: { _tag: "Ok"; value: T } | { _tag: "Error"; error: string }): T => { if (r._tag === "Error") throw new Error(r.error); return r.value; };
let n = 0, fails = 0;
for (const M of [D, V] as unknown as (typeof D)[]) {
  for (const c of fx.cases) {
    let got: unknown;
    const a = c.arg as unknown[];
    if (c.fn === "Approval_decide") {
      const r = M.decide(get(M.decodeState(a[0])), get(M.decodeCommand(a[1])));
      got = r._tag === "Ok" ? { _tag: "Ok", value: r.value.map(M.encodeEvent) } : { _tag: "Error", error: M.encodeApproval_Error(r.error) };
    } else if (c.fn === "Approval_evolve") got = M.encodeState(M.evolve(get(M.decodeState(a[0])), get(M.decodeEvent(a[1]))));
    else if (c.fn === "Approval_replay") got = M.encodeState(M.replay((c.arg as unknown[]).map((j) => get(M.decodeEvent(j)))));
    else continue;
    n++;
    if (!same(got, c.expected)) { fails++; console.log("mismatch", c.fn, JSON.stringify(got), JSON.stringify(c.expected)); }
  }
  for (const src of [`{"_tag":"Inl","value":{"id":{"$nat":"1"},"applicant":{"$nat":"2"},"amount":{"$nat":"3"},"extra":1}}`,
                     `{"_tag":"Inl","value":{"id":{"$nat":"-1"},"applicant":{"$nat":"2"},"amount":{"$nat":"3"}}}`,
                     `{"_tag":"Unknown","value":{}}`]) {
    if (M.decodeEvent(JSON.parse(src))._tag !== "Error") { fails++; console.log("accepted", src); }
  }
  const e = { kind: "approved", id: 7n, approver: 9n } as unknown as D.Event;
  if (!same(get(M.decodeEvent(JSON.parse(JSON.stringify(M.encodeEvent(e))))), e as unknown) ) { fails++; console.log("round trip"); }
}
console.log(JSON.stringify({ cases: n, fails }));
if (fails > 0 || n === 0) process.exit(1);
