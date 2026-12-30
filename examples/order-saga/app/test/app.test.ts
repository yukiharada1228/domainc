// Scenario and property tests for the order saga (ADR-0065). Self-contained
// (no test framework, no Node type definitions): failures throw, so `node`
// exits non-zero.
import * as D from "../generated/default/saga.js";
import * as V from "../generated/verified/saga.js";
import { EventStore } from "../src/store.js";
import { Orchestrator, Relay, type Envelope } from "../src/saga.js";
import { Inventory, Payment, n } from "../src/participants.js";

declare const console: { log(...a: unknown[]): void };

let passed = 0;
const failures: string[] = [];
function test(name: string, fn: () => void): void {
  try { fn(); passed++; } catch (e) { failures.push(`${name}: ${(e as Error).message}`); }
}
const show = (v: unknown) => JSON.stringify(v, (_, x) => (typeof x === "bigint" ? `${x}n` : x));
function eq<T>(got: T, want: T, what: string): void {
  if (show(got) !== show(want)) throw new Error(`${what}: got ${show(got)}, want ${show(want)}`);
}
function ok(cond: boolean, what: string): void { if (!cond) throw new Error(what); }

type Domain = typeof D | typeof V;

/** The whole system: orchestrator, relay, inventory (stock 10) and payment
 *  (limit 100). Replies are queued and delivered by `run`, so tests can
 *  duplicate or drop them. */
function system(domain: Domain, stock = 10, limit = 100) {
  const store = new EventStore<D.Event>();
  const saga = new Orchestrator(domain, store);
  const replies: Array<[string, D.Command]> = [];
  const reply = (order: string, c: D.Command) => { replies.push([order, c]); };
  const inventory = new Inventory(BigInt(stock), reply);
  const payment = new Payment(BigInt(limit), reply);
  const sent: Envelope<D.Outgoing>[] = [];
  const deliver = (m: Envelope<D.Outgoing>) => {
    sent.push(m);
    if (m.request.kind === "charge") payment.receive(m); else inventory.receive(m);
  };
  const relay = new Relay(domain, store, deliver);
  /** Relay and replies until nothing moves. `twice` delivers every reply two times. */
  const run = (twice = false) => {
    for (let i = 0; i < 20; i++) {
      relay.pump();
      if (replies.length === 0) return;
      for (const [order, c] of replies.splice(0)) {
        const r = saga.handle(order, c);
        ok(r.ok, `reply ${c.kind} refused: ${show(r)}`);
        if (twice) eq(saga.handle(order, c), { ok: true, events: [] }, `redelivered ${c.kind}`);
      }
    }
    throw new Error("did not settle");
  };
  return { store, saga, inventory, payment, relay, sent, replies, run };
}
const requests = (sent: ReadonlyArray<Envelope<D.Outgoing>>, order: string) =>
  sent.filter((m) => m.order === order).map((m) => m.request);

for (const [name, domain] of [["default", D], ["verified", V]] as const) {
  test(`${name}: reserve, charge, ship`, () => {
    const s = system(domain);
    ok(s.saga.handle("o1", { kind: "start", qty: n(3), amount: n(50) }).ok, "start");
    s.run();
    eq(s.saga.state("o1").phase, "completed", "phase");
    eq(requests(s.sent, "o1"), [{ kind: "reserveStock", qty: n(3) }, { kind: "charge", amount: n(50) }, { kind: "ship", qty: n(3) }], "requests");
    eq([s.inventory.available, s.inventory.reserved.get("o1"), s.payment.charged.get("o1")], [7n, 0n, 50n], "stock left, nothing held, charged once");
  });

  test(`${name}: payment declined, the reserved stock is released (compensation)`, () => {
    const s = system(domain);
    s.saga.handle("o2", { kind: "start", qty: n(4), amount: n(500) });
    s.run();
    eq(s.saga.state("o2").phase, "compensated", "phase");
    eq(requests(s.sent, "o2"), [{ kind: "reserveStock", qty: n(4) }, { kind: "charge", amount: n(500) }, { kind: "releaseStock", qty: n(4) }], "release the reserved quantity");
    eq([s.inventory.available, s.inventory.reserved.get("o2"), s.payment.charged.get("o2")], [10n, 0n, undefined], "back to where it started");
  });

  test(`${name}: reservation rejected, nothing to charge or undo`, () => {
    const s = system(domain, 2);
    s.saga.handle("o3", { kind: "start", qty: n(5), amount: n(10) });
    s.run();
    eq(s.saga.state("o3").phase, "failed", "phase");
    eq(requests(s.sent, "o3"), [{ kind: "reserveStock", qty: n(5) }], "only the reservation was asked for");
  });

  test(`${name}: replies delivered twice send nothing twice`, () => {
    const s = system(domain);
    s.saga.handle("o4", { kind: "start", qty: n(1), amount: n(10) });
    s.saga.handle("o5", { kind: "start", qty: n(1), amount: n(900) });
    s.run(true);
    eq([s.saga.state("o4").phase, s.saga.state("o5").phase], ["completed", "compensated"], "phases");
    eq(s.sent.length, 6, "three requests per order");
  });

  test(`${name}: the relay crashes before saving its checkpoint; participants drop the resend`, () => {
    const s = system(domain);
    s.saga.handle("o6", { kind: "start", qty: n(2), amount: n(20) });
    eq(s.relay.pump(1), 1, "sent once, then crashed");
    ok(s.relay.checkpoint === 0, "checkpoint not saved");
    s.run();
    eq(s.sent.filter((m) => m.request.kind === "reserveStock").length, 2, "the reservation was sent again");
    eq([s.saga.state("o6").phase, s.inventory.available, s.payment.charged.get("o6")], ["completed", 8n, 20n], "reserved and charged once");
  });

  test(`${name}: refusals`, () => {
    const s = system(domain);
    eq(s.saga.handle("o7", { kind: "start", qty: n(0), amount: n(1) }), { ok: false, error: "badOrder" }, "no quantity");
    eq(s.saga.handle("o7", { kind: "stockReserved" }), { ok: false, error: "unexpectedReply" }, "a reply before start");
    s.saga.handle("o7", { kind: "start", qty: n(1), amount: n(1) });
    eq(s.saga.handle("o7", { kind: "start", qty: n(1), amount: n(1) }), { ok: false, error: "alreadyStarted" }, "start twice");
    eq(s.saga.handle("o7", { kind: "paymentSucceeded" }), { ok: false, error: "unexpectedReply" }, "payment before the charge was asked for");
    s.saga.handle("o7", { kind: "stockReserved" });
    s.saga.handle("o7", { kind: "paymentSucceeded" });
    eq(s.saga.handle("o7", { kind: "paymentFailed" }), { ok: false, error: "conflictingReply" }, "payment contradicts itself");
    eq(s.saga.handle("o7", { kind: "stockRejected" }), { ok: false, error: "conflictingReply" }, "inventory contradicts itself");
  });
}

// Random replies, duplicated and out of order: the proved properties hold on
// the generated code, and both backends agree.
test("random replies: the plan, compensation, settlement; backend agreement", () => {
  let seed = 20261230;
  const rnd = (k: number) => {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) % k;
  };
  const cmds: D.Command[] = [
    { kind: "stockReserved" }, { kind: "stockRejected" }, { kind: "paymentSucceeded" },
    { kind: "paymentFailed" }, { kind: "stockReleased" }, { kind: "shipped" },
  ];
  const reached = new Set<string>();
  for (let walk = 0; walk < 300; walk++) {
    let hist: D.Event[] = [];
    const qty = n(1 + rnd(5)), amount = n(1 + rnd(9));
    for (let step = 0; step < 12; step++) {
      const c = step === 0 ? { kind: "start", qty, amount } as D.Command : cmds[rnd(cmds.length)]!;
      const sd = D.replay(hist), sv = V.replay(hist);
      eq(sd, sv, "states agree");
      const rd = D.decide(sd, c), rv = V.decide(sv, c);
      eq(rd, rv, "decisions agree");
      if (rd._tag === "Ok") hist = [...hist, ...rd.value];
      const s = D.replay(hist);
      reached.add(s.phase);
      const sent = hist.flatMap((e) => { const o = D.outgoing(e); eq(o, V.outgoing(e), "outgoing agrees"); return o._tag === "Some" ? [o.value] : []; });
      const kinds = sent.map((o) => o.kind);
      ok(new Set(kinds).size === kinds.length, `no request twice ${show(kinds)}`);
      ok(!(kinds.includes("ship") && kinds.includes("releaseStock")), "never both shipped and compensated");
      for (const o of sent) ok(("qty" in o ? o.qty === qty : o.amount === amount), `request carries the order ${show(o)}`);
      if (kinds.includes("releaseStock")) ok(hist.some((e) => e.kind === "paymentDeclined"), "release only after decline");
      if (kinds.includes("ship")) ok(hist.some((e) => e.kind === "paymentConfirmed"), "ship only after payment");
      if (s.phase === "completed") eq(kinds, ["reserveStock", "charge", "ship"], "completed plan");
      if (s.phase === "compensated") eq(kinds, ["reserveStock", "charge", "releaseStock"], "compensated plan");
      if (s.phase === "failed") eq(kinds, ["reserveStock"], "failed plan");
    }
  }
  for (const p of ["completed", "compensated", "failed"]) ok(reached.has(p), `walks reach ${p}`);
});

console.log(JSON.stringify({ passed, failures }));
if (failures.length > 0) throw new Error(`${failures.length} test(s) failed`);
