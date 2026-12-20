// Scenario and property tests for the inventory app. Self-contained (no test
// framework, no Node type definitions): failures throw, so `node` exits
// non-zero.
import * as D from "../generated/default/inventory.js";
import * as V from "../generated/verified/inventory.js";
import { ConcurrencyError, EventStore } from "../src/store.js";
import { WarehouseService } from "../src/service.js";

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

const n = (x: number) => BigInt(x) as D.Nat;
const C = {
  expect: (sku: number, qty: number): D.Command => ({ kind: "expect", sku: n(sku), qty: n(qty) }),
  receive: (sku: number, qty: number): D.Command => ({ kind: "receive", sku: n(sku), qty: n(qty) }),
  reserve: (order: number, sku: number, qty: number): D.Command => ({ kind: "reserve", order: n(order), sku: n(sku), qty: n(qty) }),
  release: (order: number): D.Command => ({ kind: "release", order: n(order) }),
  ship: (order: number): D.Command => ({ kind: "ship", order: n(order) }),
  adjust: (sku: number, counted: number, reason: D.Reason): D.Command => ({ kind: "adjust", sku: n(sku), counted: n(counted), reason }),
};
// Both backends expose the same types (#115), so one helper serves both.
const stockOf = (s: D.State, sku: number) => s.stocks.find((x) => x.sku === n(sku));

const backends = [
  { name: "default", svc: () => new WarehouseService(D) },
  { name: "verified", svc: () => new WarehouseService(V) },
] as const;

for (const { name, svc } of backends) {
  test(`${name}: receive, reserve, ship`, () => {
    const w = svc();
    ok(w.handle("w1", C.expect(7, 10)).ok, "expect");
    ok(w.handle("w1", C.receive(7, 10)).ok, "receive");
    eq(stockOf(w.state("w1"), 7), { sku: n(7), onHand: n(10), reserved: n(0), incoming: n(0) }, "after receipt");
    const r = w.handle("w1", C.reserve(100, 7, 4));
    if (!r.ok) throw new Error("reserve refused");
    eq(r.events, [{ kind: "reserved", order: n(100), sku: n(7), qty: n(4) }], "reserved event");
    const s = w.handle("w1", C.ship(100));
    if (!s.ok) throw new Error("ship refused");
    eq(s.events, [{ kind: "shipped", order: n(100), sku: n(7), qty: n(4) }], "ship uses the reservation's sku and qty");
    eq(stockOf(s.state, 7), { sku: n(7), onHand: n(6), reserved: n(0), incoming: n(0) }, "after shipment");
    eq(s.state.reservations, [], "reservation consumed");
  });

  test(`${name}: no overbooking, no double reservation, unknown SKU`, () => {
    const w = svc();
    w.handle("w2", C.receive(1, 5));
    ok(w.handle("w2", C.reserve(1, 1, 3)).ok, "first reservation");
    eq(w.handle("w2", C.reserve(2, 1, 3)), { ok: false, error: "insufficient" } as never, "3 + 3 > 5");
    eq(w.handle("w2", C.reserve(1, 1, 1)), { ok: false, error: "duplicateOrder" } as never, "same order twice");
    eq(w.handle("w2", C.reserve(3, 9, 1)), { ok: false, error: "unknownSku" } as never, "never received");
    eq(w.handle("w2", C.reserve(4, 1, 0)), { ok: false, error: "zeroQty" } as never, "zero quantity");
    eq(stockOf(w.state("w2"), 1)?.reserved, n(3), "refusals change nothing");
  });

  test(`${name}: release returns stock to the pool`, () => {
    const w = svc();
    w.handle("w3", C.receive(2, 4));
    w.handle("w3", C.reserve(10, 2, 4));
    eq(w.handle("w3", C.reserve(11, 2, 1)), { ok: false, error: "insufficient" } as never, "all reserved");
    ok(w.handle("w3", C.release(10)).ok, "release");
    ok(w.handle("w3", C.reserve(11, 2, 1)).ok, "reserve after release");
    eq(w.handle("w3", C.ship(10)), { ok: false, error: "unknownOrder" } as never, "released order cannot ship");
  });

  test(`${name}: stock count adjustments carry a reason and respect reservations`, () => {
    const w = svc();
    w.handle("w4", C.receive(3, 10));
    w.handle("w4", C.reserve(20, 3, 6));
    eq(w.handle("w4", C.adjust(3, 5, "lost")), { ok: false, error: "belowReserved" } as never, "cannot count below reserved");
    eq(w.handle("w4", C.adjust(3, 10, "recount")), { ok: false, error: "noChange" } as never, "no difference, no event");
    const a = w.handle("w4", C.adjust(3, 7, "damaged"));
    if (!a.ok) throw new Error("adjust refused");
    eq(a.events, [{ kind: "adjusted", sku: n(3), before: n(10), after: n(7), reason: "damaged" }], "difference recorded with its reason");
    eq(stockOf(a.state, 3)?.onHand, n(7), "on hand follows the count");
  });

  test(`${name}: several SKUs stay independent`, () => {
    const w = svc();
    w.handle("w5", C.receive(1, 2));
    w.handle("w5", C.receive(2, 3));
    w.handle("w5", C.reserve(1, 2, 3));
    eq(w.handle("w5", C.reserve(2, 1, 3)), { ok: false, error: "insufficient" } as never, "sku 1 has only 2");
    eq(w.state("w5").stocks.map((s) => [s.sku, s.onHand, s.reserved]), [[n(1), n(2), n(0)], [n(2), n(3), n(3)]], "per-SKU state");
  });
}

test("concurrent writers are detected by the store", () => {
  const store = new EventStore<D.Event>();
  const w = new WarehouseService(D, store);
  w.handle("w6", C.receive(1, 1));
  const v = store.load("w6").version;
  store.append("w6", v, [{ kind: "received", sku: n(1), qty: n(1) }]);
  let raised = false;
  try { store.append("w6", v, [{ kind: "received", sku: n(1), qty: n(1) }]); } catch (e) { raised = e instanceof ConcurrencyError; }
  ok(raised, "stale version rejected");
});

// Random walks: the proved invariants hold on every reachable state, and both
// backends compute the same decisions and states.
test("random walks: invariants and backend agreement", () => {
  // #149: mulberry32 (32-bit integer arithmetic; the former float LCG lost
  // precision and got stuck at 0, so every walk repeated one command)
  let seed = 20261218;
  const rnd = (k: number) => {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) % k;
  };
  const reasons: D.Reason[] = ["damaged", "lost", "found", "recount"];
  const accepted = new Map<string, number>();
  for (let walk = 0; walk < 200; walk++) {
    let hist: D.Event[] = [];
    for (let step = 0; step < 40; step++) {
      const sku = rnd(3), order = rnd(6), qty = rnd(5);
      const c = [C.expect(sku, qty), C.receive(sku, qty), C.reserve(order, sku, qty), C.release(order), C.ship(order),
        C.adjust(sku, rnd(12), reasons[rnd(4)] ?? "recount")][rnd(6)] as D.Command;
      const sd = D.replay(hist), sv = V.replay(hist);
      eq(sd, sv, "states agree");
      const rd = D.decide(sd, c), rv = V.decide(sv, c);
      eq(rd, rv, "decisions agree");
      if (rd._tag === "Ok") { hist = [...hist, ...rd.value]; accepted.set(c.kind, (accepted.get(c.kind) ?? 0) + 1); }
      const s = D.replay(hist);
      for (const st of s.stocks) ok(st.reserved <= st.onHand, `reserved ≤ on hand for sku ${st.sku}: ${show(st)}`);
      const orders = s.reservations.map((r) => r.order);
      ok(new Set(orders).size === orders.length, `orders unique: ${show(orders)}`);
      for (const r of s.reservations) {
        const st = s.stocks.find((x) => x.sku === r.sku);
        ok(st !== undefined && r.qty <= st.reserved, `reservation covered by reserved stock: ${show(r)}`);
      }
    }
  }
  // #149: the walks really vary: every command kind is accepted many times
  for (const k of ["expect", "receive", "reserve", "release", "ship", "adjust"]) ok((accepted.get(k) ?? 0) >= 20, `${k} accepted ${accepted.get(k) ?? 0} times`);
});

console.log(JSON.stringify({ passed, failures }));
if (failures.length > 0) throw new Error(`${failures.length} test(s) failed`);
