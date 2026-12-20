// Cross-language trace (with ../../goapp and ../../rsapp): the same
// generator, seed and command shapes; prints, per walk, each step's draws and
// outcome and the final state in the wire JSON format of the fixtures.
import * as D from "../generated/default/approval.js";

declare const console: { log(...a: unknown[]): void };

let seed = 20261220;
const rnd = (k: number) => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) % k;
};
const n = (x: number) => BigInt(x) as D.Nat;
const amounts = [0, 1, 99999, 100000, 250000];
const kinds = ["submit", "approve", "approve", "sendBack", "resubmit", "withdraw", "finalize", "finalize"] as const;
const walks: unknown[] = [];
for (let walk = 0; walk < 200; walk++) {
  let hist: D.Event[] = [];
  const steps: unknown[] = [];
  for (let step = 0; step < 40; step++) {
    const id = rnd(4), who = rnd(4), amount = amounts[rnd(amounts.length)]!, k = rnd(kinds.length);
    const kind = kinds[k]!;
    const c: D.Command =
      kind === "submit" ? { kind, id: n(id), applicant: n(who), amount: n(amount) }
      : kind === "approve" ? { kind, id: n(id), approver: n(who) }
      : kind === "resubmit" ? { kind, id: n(id), amount: n(amount) }
      : { kind, id: n(id) };
    const r = D.decide(D.replay(hist), c);
    if (r._tag === "Ok") hist = [...hist, ...r.value];
    steps.push([kind, id, who, amount, r._tag === "Ok" ? "ok" : r.error]);
  }
  walks.push({ steps, state: D.encodeState(D.replay(hist)) });
}
console.log(JSON.stringify(walks));
