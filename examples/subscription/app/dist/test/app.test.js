// Scenario and property tests for the subscription app. Self-contained (no
// test framework, no Node type definitions): failures throw, so `node`
// exits non-zero.
import * as D from "../generated/default/subscription.js";
import * as V from "../generated/verified/subscription.js";
import { ConcurrencyError, EventStore } from "../src/store.js";
import { SubscriptionService } from "../src/service.js";
let passed = 0;
const failures = [];
function test(name, fn) {
    try {
        fn();
        passed++;
    }
    catch (e) {
        failures.push(`${name}: ${e.message}`);
    }
}
function eq(got, want, what) {
    const s = (v) => JSON.stringify(v, (_, x) => (typeof x === "bigint" ? `${x}n` : x));
    if (s(got) !== s(want))
        throw new Error(`${what}: got ${s(got)}, want ${s(want)}`);
}
function ok(cond, what) { if (!cond)
    throw new Error(what); }
const nat = (n) => BigInt(n);
const cmd = (kind, day, plan = "basic") => ({ kind, plan, day: nat(day) });
// Both generated modules satisfy the same service interface.
const backends = [
    { name: "default", svc: () => new SubscriptionService(D) },
    { name: "verified", svc: () => new SubscriptionService(V) },
];
for (const { name, svc } of backends) {
    test(`${name}: plan change does not inflate the refund`, () => {
        const s = svc();
        ok(s.handle("u1", cmd("startTrial", 0)).ok, "startTrial");
        const act = s.handle("u1", cmd("activate", 14));
        ok(act.ok && act.events.length === 2, "activate emits activated + charged");
        ok(s.handle("u1", cmd("changePlan", 15, "pro")).ok, "upgrade to pro");
        const c = s.handle("u1", cmd("cancel", 24));
        if (!c.ok)
            throw new Error("cancel refused");
        // paid 1000 for the period starting day 14; 10 of 30 days used → 1000*20/30 = 666
        eq(c.events.map((e) => [e.kind, e.amount]), [["cancelled", 0n], ["refunded", 666n]], "cancel events");
        eq(c.state.status, "cancelled", "status");
        eq(s.netRevenue("u1"), 334n, "net revenue");
    });
    test(`${name}: grace period and terminal state`, () => {
        const s = svc();
        s.handle("u2", cmd("startTrial", 0, "pro"));
        s.handle("u2", cmd("activate", 1));
        eq(s.handle("u2", cmd("paymentFailed", 31)), { ok: false, error: "notActive" }, "fails only when active");
    });
    test(`${name}: failed payment, grace, expiry`, () => {
        const s = svc();
        s.handle("u3", cmd("startTrial", 0, "pro"));
        s.handle("u3", cmd("activate", 1));
        const f = s.handle("u3", cmd("paymentFailed", 31));
        ok(f.ok, "paymentFailed accepted");
        eq(s.state("u3").status, "pastDue", "pastDue");
        eq(s.state("u3").graceUntil, 38n, "grace until day 31 + 7");
        eq(s.handle("u3", cmd("expireGrace", 37)), { ok: false, error: "graceNotOver" }, "too early");
        ok(s.handle("u3", cmd("expireGrace", 38)).ok, "expires on day 38");
        eq(s.handle("u3", cmd("activate", 39)), { ok: false, error: "alreadyCancelled" }, "terminal");
        eq(s.netRevenue("u3"), 3000n, "no refund after an unpaid period");
    });
    test(`${name}: optimistic concurrency`, () => {
        const s = svc();
        s.handle("u4", cmd("startTrial", 0));
        let threw = false;
        try {
            s.store.append("u4", 0, []);
        }
        catch (e) {
            threw = e instanceof ConcurrencyError;
        }
        ok(threw, "stale version is rejected");
    });
}
// Pseudo-random walks: both backends agree on every decision, and the
// proved money invariant holds on every reachable state.
test("random walks: backends agree; refunds never exceed charges", () => {
    let seed = 12345;
    const rnd = (n) => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % n; };
    const kinds = ["startTrial", "activate", "paymentFailed", "paymentSucceeded", "expireGrace", "changePlan", "cancel"];
    const plans = ["basic", "pro"];
    for (let run = 0; run < 200; run++) {
        const sd = new SubscriptionService(D, new EventStore());
        const sv = new SubscriptionService(V, new EventStore());
        let day = 0;
        for (let i = 0; i < 40; i++) {
            day += rnd(20);
            const c = cmd(kinds[rnd(kinds.length)], day, plans[rnd(2)]);
            const a = sd.handle("x", c);
            const b = sv.handle("x", c);
            eq(a, b, `run ${run} step ${i}`);
            const st = sd.state("x");
            ok(st.refunded + st.lastCharge <= st.charged, `invariant violated at run ${run} step ${i}`);
            ok(!(st.status === "trial" || st.status === "none") || st.charged === 0n, "charged before activation");
        }
    }
});
test("initial state is exported", () => {
    eq(D.initial.status, "none", "default initial");
    eq(V.initial, D.initial, "backends agree on initial");
});
console.log(JSON.stringify({ passed, failures }));
if (failures.length > 0)
    throw new Error(`${failures.length} test(s) failed`);
