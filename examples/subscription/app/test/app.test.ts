// Scenario and property tests for the subscription app. Self-contained (no
// test framework, no Node type definitions): failures throw, so `node`
// exits non-zero.
import * as D from "../generated/default/subscription.js";
import * as V from "../generated/verified/subscription.js";
import { ConcurrencyError, EventStore } from "../src/store.js";
import { SubscriptionService } from "../src/service.js";

declare const console: { log(...a: unknown[]): void };

let passed = 0;
const failures: string[] = [];
function test(name: string, fn: () => void): void {
  try { fn(); passed++; } catch (e) { failures.push(`${name}: ${(e as Error).message}`); }
}
function eq<T>(got: T, want: T, what: string): void {
  const s = (v: unknown) => JSON.stringify(v, (_, x) => (typeof x === "bigint" ? `${x}n` : x));
  if (s(got) !== s(want)) throw new Error(`${what}: got ${s(got)}, want ${s(want)}`);
}
function ok(cond: boolean, what: string): void { if (!cond) throw new Error(what); }

const nat = (n: number) => BigInt(n) as D.Nat;
const cmd = (kind: D.CommandKind, day: number, plan: D.Plan = "basic"): D.Command => ({ kind, plan, day: nat(day) });

// #115: both backends expose the same types (Nat is a branded bigint in
// both), so a value from one can be used where the other's type is expected.
const sameState: D.Sub = V.replay([]);
const sameEvents: ReadonlyArray<V.Event> = D.replay([]).status === "none" ? [] : [];
void sameState; void sameEvents;

// Both generated modules satisfy the same service interface.
const backends = [
  { name: "default", svc: () => new SubscriptionService(D) },
  { name: "verified", svc: () => new SubscriptionService(V) },
] as const;

for (const { name, svc } of backends) {
  test(`${name}: plan change does not inflate the refund`, () => {
    const s = svc();
    ok(s.handle("u1", cmd("startTrial", 0)).ok, "startTrial");
    const act = s.handle("u1", cmd("activate", 14));
    ok(act.ok && act.events.length === 2, "activate emits activated + charged");
    ok(s.handle("u1", cmd("changePlan", 15, "pro")).ok, "upgrade to pro");
    const c = s.handle("u1", cmd("cancel", 24));
    if (!c.ok) throw new Error("cancel refused");
    // paid 1000 for the period starting day 14; 10 of 30 days used → 1000*20/30 = 666
    eq(c.events, [{ kind: "cancelled" }, { kind: "refunded", amount: nat(666) }], "cancel events (discriminated union)");
    const refund = c.events.find((e) => e.kind === "refunded");
    ok(refund !== undefined && refund.kind === "refunded" && refund.amount === 666n, "narrowing on kind");
    eq(c.state.status, "cancelled", "status");
    eq(s.netRevenue("u1"), 334n, "net revenue");
  });

  test(`${name}: a payment can only fail on an active subscription`, () => {
    const s = svc();
    s.handle("u2", cmd("startTrial", 0, "pro"));
    eq(s.handle("u2", cmd("paymentFailed", 5)), { ok: false, error: "notActive" } as never, "refused during trial");
    eq(s.state("u2").status, "trial", "state unchanged after a refusal");
  });

  test(`${name}: failed payment, grace, expiry`, () => {
    const s = svc();
    s.handle("u3", cmd("startTrial", 0, "pro"));
    s.handle("u3", cmd("activate", 1));
    const f = s.handle("u3", cmd("paymentFailed", 31));
    ok(f.ok, "paymentFailed accepted");
    eq(s.state("u3").status, "pastDue", "pastDue");
    eq(s.state("u3").graceUntil, 38n, "grace until day 31 + 7");
    eq(s.handle("u3", cmd("expireGrace", 37)), { ok: false, error: "graceNotOver" } as never, "too early");
    ok(s.handle("u3", cmd("expireGrace", 38)).ok, "expires on day 38");
    eq(s.handle("u3", cmd("activate", 39)), { ok: false, error: "alreadyCancelled" } as never, "terminal");
    eq(s.netRevenue("u3"), 3000n, "no refund after an unpaid period");
  });

  test(`${name}: optimistic concurrency`, () => {
    const s = svc();
    s.handle("u4", cmd("startTrial", 0));
    let threw = false;
    try { s.store.append("u4", 0, []); } catch (e) { threw = e instanceof ConcurrencyError; }
    ok(threw, "stale version is rejected");
  });
}

// Pseudo-random walks: both backends agree on every decision, and the
// proved money invariant holds on every reachable state.
test("random walks: backends agree; refunds never exceed charges", () => {
  // #149: mulberry32 (32-bit integer arithmetic; the former float LCG lost
  // precision and got stuck at 0, so every walk repeated one command)
  let seed = 12345;
  const rnd = (k: number) => {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) % k;
  };
  const kinds: D.CommandKind[] = ["startTrial", "activate", "paymentFailed", "paymentSucceeded", "expireGrace", "changePlan", "cancel"];
  const plans: D.Plan[] = ["basic", "pro"];
  const accepted = new Map<string, number>();
  for (let run = 0; run < 200; run++) {
    const sd = new SubscriptionService(D, new EventStore<D.Event>());
    const sv = new SubscriptionService(V, new EventStore<V.Event>());
    let day = 0;
    for (let i = 0; i < 40; i++) {
      day += rnd(20);
      const c = cmd(kinds[rnd(kinds.length)] as D.CommandKind, day, plans[rnd(2)] as D.Plan);
      const a = sd.handle("x", c);
      const b = sv.handle("x", c);
      eq(a, b as unknown as typeof a, `run ${run} step ${i}`);
      if (a.ok) accepted.set(c.kind, (accepted.get(c.kind) ?? 0) + 1);
      const st = sd.state("x");
      ok(st.refunded + st.lastCharge <= st.charged, `invariant violated at run ${run} step ${i}`);
      ok(!(st.status === "trial" || st.status === "none") || st.charged === 0n, "charged before activation");
    }
  }
  // #149: the walks really vary: every command kind is accepted many times
  for (const k of kinds) ok((accepted.get(k) ?? 0) >= 20, `${k} accepted ${accepted.get(k) ?? 0} times`);
});

test("initial state is exported", () => {
  eq(D.initial.status, "none", "default initial");
  eq(V.initial, D.initial as unknown as typeof V.initial, "backends agree on initial");
});

console.log(JSON.stringify({ passed, failures }));
if (failures.length > 0) throw new Error(`${failures.length} test(s) failed`);
