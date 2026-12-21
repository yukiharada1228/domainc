// Scenario, property and fixture tests for the reservation app. Self-contained
// (no test framework, no Node type definitions): failures throw, so `node`
// exits non-zero.
import * as D from "../generated/default/reservation.js";
import * as V from "../generated/verified/reservation.js";
import { ReservationService } from "../src/service.js";
import { ConcurrencyError } from "../src/store.js";
import { Rng, draw, command, SEED, WALKS, STEPS } from "../src/walk.js";

declare const console: { log(...a: unknown[]): void };
declare const process: { argv: string[]; env: Record<string, string | undefined>; getBuiltinModule(m: "fs"): { readFileSync(p: string, e: "utf8"): string } };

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
  addItem: (sku: number, stock: number): D.Command => ({ kind: "addItem", sku: n(sku), stock: n(stock) }),
  restock: (sku: number, qty: number): D.Command => ({ kind: "restock", sku: n(sku), qty: n(qty) }),
  hold: (id: number, sku: number, customer: number, qty: number, ttl: number): D.Command =>
    ({ kind: "hold", id: n(id), sku: n(sku), customer: n(customer), qty: n(qty), ttl: n(ttl) }),
  confirm: (id: number): D.Command => ({ kind: "confirm", id: n(id) }),
  cancel: (id: number): D.Command => ({ kind: "cancel", id: n(id) }),
  expire: (id: number): D.Command => ({ kind: "expire", id: n(id) }),
  fulfill: (id: number): D.Command => ({ kind: "fulfill", id: n(id) }),
  tick: (k: number): D.Command => ({ kind: "tick", n: n(k) }),
};
const refused = (error: D.Reservation_Error) => ({ ok: false, error }) as never;
const item = (s: D.State, sku: number) => s.items.find((i) => i.sku === n(sku));
const booking = (s: D.State, id: number) => s.bookings.find((b) => b.id === n(id));

const backends = [
  { name: "default", svc: () => new ReservationService(D) },
  { name: "verified", svc: () => new ReservationService(V) },
] as const;

for (const { name, svc } of backends) {
  test(`${name}: hold, confirm before the deadline, fulfill`, () => {
    const w = svc();
    ok(w.handle("tokyo", C.addItem(1, 10)).ok, "add item");
    const h = w.handle("tokyo", C.hold(100, 1, 7, 4, 3));
    if (!h.ok) throw new Error("hold refused");
    eq(h.events, [{ kind: "held", id: n(100), sku: n(1), customer: n(7), qty: n(4), deadline: n(3) }], "held event (deadline = now + ttl)");
    eq(item(w.state("tokyo"), 1), { sku: n(1), stock: n(10), reserved: n(4) }, "reserved");
    eq(w.handle("tokyo", C.fulfill(100)), refused("notConfirmed"), "fulfil an unconfirmed hold");
    ok(w.handle("tokyo", C.tick(2)).ok, "time passes");
    ok(w.handle("tokyo", C.confirm(100)).ok, "confirm before the deadline");
    eq(w.handle("tokyo", C.confirm(100)), refused("notHeld"), "confirm twice");
    ok(w.handle("tokyo", C.fulfill(100)).ok, "fulfil");
    eq(item(w.state("tokyo"), 1), { sku: n(1), stock: n(6), reserved: n(0) }, "stock leaves on fulfilment");
    eq(booking(w.state("tokyo"), 100)?.status, "fulfilled", "status");
  });

  test(`${name}: no overselling, no double booking`, () => {
    const w = svc();
    w.handle("tokyo", C.addItem(1, 5));
    ok(w.handle("tokyo", C.hold(1, 1, 7, 3, 5)).ok, "first hold");
    eq(w.handle("tokyo", C.hold(2, 1, 8, 3, 5)), refused("insufficientStock"), "3 + 3 > 5");
    eq(w.handle("tokyo", C.hold(2, 1, 7, 1, 5)), refused("doubleBooking"), "same customer, same item");
    eq(w.handle("tokyo", C.hold(1, 1, 8, 1, 5)), refused("duplicateBooking"), "booking id reused");
    eq(w.handle("tokyo", C.hold(2, 9, 8, 1, 5)), refused("unknownItem"), "unknown item");
    eq(w.handle("tokyo", C.hold(2, 1, 8, 0, 5)), refused("badQuantity"), "zero quantity");
    eq(w.handle("tokyo", C.hold(2, 1, 8, 1, 0)), refused("badQuantity"), "zero ttl");
    ok(w.handle("tokyo", C.hold(2, 1, 8, 2, 5)).ok, "exactly the free stock");
    ok(w.handle("tokyo", C.restock(1, 4)).ok, "restock");
    ok(w.handle("tokyo", C.cancel(1)).ok, "cancel releases");
    ok(w.handle("tokyo", C.hold(3, 1, 7, 7, 5)).ok, "a cancelled booking does not block the customer");
    eq(item(w.state("tokyo"), 1), { sku: n(1), stock: n(9), reserved: n(9) }, "fully reserved");
    eq(w.handle("tokyo", C.addItem(1, 1)), refused("duplicateItem"), "item added twice");
    eq(w.handle("tokyo", C.restock(1, 0)), refused("badQuantity"), "restock nothing");
  });

  test(`${name}: holds expire at their deadline, not before`, () => {
    const w = svc();
    w.handle("tokyo", C.addItem(1, 2));
    w.handle("tokyo", C.hold(1, 1, 7, 2, 2));
    eq(w.handle("tokyo", C.expire(1)), refused("notYetDue"), "before the deadline");
    w.handle("tokyo", C.tick(2));
    eq(w.handle("tokyo", C.confirm(1)), refused("holdExpired"), "confirm at the deadline");
    ok(w.handle("tokyo", C.expire(1)).ok, "expire at the deadline");
    eq(item(w.state("tokyo"), 1)?.reserved, n(0), "released");
    eq(w.handle("tokyo", C.tick(0)), refused("badQuantity"), "time does not stand still");
  });

  test(`${name}: closed bookings are frozen; streams are independent and versioned`, () => {
    const w = svc();
    w.handle("tokyo", C.addItem(1, 9));
    w.handle("tokyo", C.hold(1, 1, 7, 1, 9));
    w.handle("tokyo", C.cancel(1));
    for (const c of [C.hold(1, 1, 7, 1, 9), C.confirm(1), C.cancel(1), C.expire(1), C.fulfill(1)]) ok(!w.handle("tokyo", c).ok, `cancelled booking accepts ${c.kind}`);
    eq(w.handle("tokyo", C.cancel(1)), refused("notActive"), "cancel twice");
    eq(w.handle("tokyo", C.confirm(42)), refused("unknownBooking"), "unknown booking");
    eq(w.handle("osaka", C.hold(1, 1, 7, 1, 9)), refused("unknownItem"), "another warehouse has no items");
    const { version } = w.store.load("tokyo");
    eq(version, 3, "three events");
    let raised = false;
    try { w.store.append("tokyo", version - 1, []); } catch (e) { raised = e instanceof ConcurrencyError; }
    ok(raised, "stale version rejected");
  });
}

// One helper serves both backends' states.
const activeCount = (s: D.State) => s.bookings.filter((b) => b.status === "held" || b.status === "confirmed").length;
eq(activeCount(V.replay([])), 0, "both backends share types");

const active = (b: D.Booking) => b.status === "held" || b.status === "confirmed";

test("random walks: invariants on every state, backends agree, every command accepted", () => {
  const r = new Rng(SEED);
  const accepted = new Map<string, number>();
  for (let walk = 0; walk < WALKS; walk++) {
    let hist: D.Event[] = [];
    let now = 0n;
    for (let step = 0; step < STEPS; step++) {
      const c = command(draw(r));
      const sd = D.replay(hist), sv = V.replay(hist);
      eq(sd, sv, "states agree");
      const rd = D.decide(sd, c), rv = V.decide(sv, c);
      eq(rd, rv, "decisions agree");
      if (rd._tag === "Ok") {
        accepted.set(c.kind, (accepted.get(c.kind) ?? 0) + 1);
        hist = [...hist, ...rd.value];
      }
      const s = D.replay(hist);
      eq(new Set(s.items.map((i) => i.sku)).size, s.items.length, "unique skus");
      eq(new Set(s.bookings.map((b) => b.id)).size, s.bookings.length, "unique booking ids");
      for (const i of s.items) {
        ok(i.reserved <= i.stock, `oversold ${show(i)}`);
        const held = s.bookings.filter((b) => b.sku === i.sku && active(b)).reduce((a, b) => a + b.qty, 0n);
        eq(i.reserved, held, `reserved = active quantities ${show(i)}`);
      }
      const pairs = s.bookings.filter(active).map((b) => `${b.customer}/${b.sku}`);
      eq(new Set(pairs).size, pairs.length, "one active booking per customer and item");
      ok(s.now >= now, "time never goes back");
      now = s.now;
    }
  }
  for (const k of ["addItem", "restock", "hold", "confirm", "cancel", "expire", "fulfill", "tick"]) ok((accepted.get(k) ?? 0) >= 20, `${k} accepted ${accepted.get(k) ?? 0} times`);
  console.log(JSON.stringify({ accepted: Object.fromEntries(accepted) }));
});

// Every testgen case of decide / evolve / replay, decoded into the named
// types, run through the façade and encoded back, equals the Lean result.
const canon = (v: unknown): unknown =>
  Array.isArray(v) ? v.map(canon) : v !== null && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, canon((v as Record<string, unknown>)[k])])) : v;
const fixturesPath = process.env["RESERVATION_FIXTURES"] ?? "fixtures/reservation.fixtures.json";
const fx = JSON.parse(process.getBuiltinModule("fs").readFileSync(fixturesPath, "utf8")) as { cases: { fn: string; arg: unknown; expected: unknown }[] };
for (const [label, M] of [["default", D], ["verified", V]] as const) {
  test(`${label}: every decide / evolve / replay fixture through the façade`, () => {
    const count = new Map<string, number>();
    const get = <T>(r: D.Result<T, string>): T => { if (r._tag === "Error") throw new Error(`decode: ${r.error}`); return r.value; };
    for (const c of fx.cases) {
      let got: unknown;
      if (c.fn === "Reservation_decide") {
        const [s, cmd] = c.arg as [unknown, unknown];
        const r = M.decide(get(M.decodeState(s)), get(M.decodeCommand(cmd)));
        got = r._tag === "Ok" ? { _tag: "Ok", value: r.value.map(M.encodeEvent) } : { _tag: "Error", error: r.error };
      } else if (c.fn === "Reservation_evolve") {
        const [s, e] = c.arg as [unknown, unknown];
        got = M.encodeState(M.evolve(get(M.decodeState(s)), get(M.decodeEvent(e))));
      } else if (c.fn === "Reservation_replay") {
        got = M.encodeState(M.replay((c.arg as unknown[]).map((e) => get(M.decodeEvent(e)))));
      } else continue;
      count.set(c.fn, (count.get(c.fn) ?? 0) + 1);
      eq(JSON.stringify(canon(got)), JSON.stringify(canon(c.expected)), `${c.fn} ${JSON.stringify(c.arg)}`);
    }
    for (const f of ["Reservation_decide", "Reservation_evolve", "Reservation_replay"]) ok((count.get(f) ?? 0) > 0, `no ${f} cases`);
  });
}

console.log(JSON.stringify({ passed, failures }));
if (failures.length > 0) throw new Error(`${failures.length} test(s) failed`);
