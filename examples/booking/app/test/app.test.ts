// Scenario and property tests for the booking app (a project-side domain,
// #83). Self-contained (no test framework, no Node type definitions):
// failures throw, so `node` exits non-zero.
import * as D from "../generated/default/booking.js";
import * as V from "../generated/verified/booking.js";
import { CalendarService } from "../src/service.js";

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
  book: (id: number, room: number, user: number, start: number, stop: number): D.Command =>
    ({ kind: "book", id: n(id), room: n(room), user: n(user), start: n(start), stop: n(stop) }),
  cancel: (id: number): D.Command => ({ kind: "cancel", id: n(id) }),
  reschedule: (id: number, start: number, stop: number): D.Command => ({ kind: "reschedule", id: n(id), start: n(start), stop: n(stop) }),
};
const refused = (error: D.Booking_Error) => ({ ok: false, error }) as never;
const slotsOf = (s: D.State) => s.slots.map((x) => [Number(x.id), Number(x.room), Number(x.start), Number(x.stop)]);

const backends = [
  { name: "default", svc: () => new CalendarService(D) },
  { name: "verified", svc: () => new CalendarService(V) },
] as const;

for (const { name, svc } of backends) {
  test(`${name}: book, then adjacent and other-room bookings`, () => {
    const c = svc();
    const r = c.handle("hq", C.book(1, 10, 100, 9, 11));
    if (!r.ok) throw new Error("first booking refused");
    eq(r.events, [{ kind: "booked", id: n(1), room: n(10), user: n(100), start: n(9), stop: n(11) }], "booked event");
    ok(c.handle("hq", C.book(2, 10, 101, 11, 12)).ok, "touching ranges [9,11) and [11,12) do not overlap");
    ok(c.handle("hq", C.book(3, 20, 102, 9, 11)).ok, "the same time in another room");
    eq(slotsOf(c.state("hq")), [[1, 10, 9, 11], [2, 10, 11, 12], [3, 20, 9, 11]], "state");
  });

  test(`${name}: overlaps, bad ranges and duplicate ids are refused`, () => {
    const c = svc();
    c.handle("hq", C.book(1, 10, 100, 9, 11));
    eq(c.handle("hq", C.book(2, 10, 101, 10, 12)), refused("overlap"), "[10,12) overlaps [9,11)");
    eq(c.handle("hq", C.book(3, 10, 101, 8, 20)), refused("overlap"), "a containing range overlaps");
    eq(c.handle("hq", C.book(4, 10, 101, 12, 12)), refused("badRange"), "empty range");
    eq(c.handle("hq", C.book(5, 10, 101, 13, 12)), refused("badRange"), "reversed range");
    eq(c.handle("hq", C.book(1, 30, 101, 1, 2)), refused("duplicateId"), "id already used");
    eq(c.state("hq").slots.length, 1, "refusals change nothing");
  });

  test(`${name}: per-user limit, freed by cancellation`, () => {
    const c = svc();
    for (let i = 0; i < 3; i++) ok(c.handle("hq", C.book(i, i, 7, 9, 10)).ok, `booking ${i}`);
    eq(c.handle("hq", C.book(9, 9, 7, 9, 10)), refused("limitReached"), "a fourth booking for user 7");
    ok(c.handle("hq", C.book(10, 9, 8, 9, 10)).ok, "another user is not limited");
    ok(c.handle("hq", C.cancel(0)).ok, "cancel one");
    ok(c.handle("hq", C.book(11, 9, 7, 10, 11)).ok, "user 7 can book again");
    eq(c.handle("hq", C.cancel(0)), refused("unknownBooking"), "cancelled twice");
  });

  test(`${name}: reschedule checks the other bookings of the room, not itself`, () => {
    const c = svc();
    c.handle("hq", C.book(1, 10, 100, 9, 11));
    c.handle("hq", C.book(2, 10, 101, 13, 15));
    ok(c.handle("hq", C.reschedule(1, 10, 12)).ok, "overlapping its own old range is fine");
    eq(c.handle("hq", C.reschedule(1, 12, 14)), refused("overlap"), "would overlap booking 2");
    eq(c.handle("hq", C.reschedule(1, 14, 14)), refused("badRange"), "empty range");
    eq(c.handle("hq", C.reschedule(9, 1, 2)), refused("unknownBooking"), "unknown id");
    eq(slotsOf(c.state("hq")), [[1, 10, 10, 12], [2, 10, 13, 15]], "only booking 1 moved");
  });
}

// #115: one helper serves both backends' states.
const roomsBooked = (s: D.State) => new Set(s.slots.map((x) => x.room)).size;
eq(roomsBooked(V.replay([])), 0, "both backends share types");

// Random walks: the proved invariants hold on every reachable state, and both
// backends compute the same decisions and states.
test("random walks: no overlap, unique ids, limit, valid ranges, backend agreement", () => {
  // #149: mulberry32 (32-bit integer arithmetic; the former float LCG lost
  // precision and got stuck at 0, so every walk repeated one command)
  let seed = 20261219;
  const rnd = (k: number) => {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) % k;
  };
  const accepted = new Map<string, number>();
  for (let walk = 0; walk < 200; walk++) {
    let hist: D.Event[] = [];
    for (let step = 0; step < 40; step++) {
      const id = rnd(8), room = rnd(3), user = rnd(3), start = rnd(12), len = rnd(4);
      const c = [C.book(id, room, user, start, start + len), C.cancel(id), C.reschedule(id, start, start + len)][rnd(3)] as D.Command;
      const sd = D.replay(hist), sv = V.replay(hist);
      eq(sd, sv, "states agree");
      const rd = D.decide(sd, c), rv = V.decide(sv, c);
      eq(rd, rv, "decisions agree");
      if (rd._tag === "Ok") { hist = [...hist, ...rd.value]; accepted.set(c.kind, (accepted.get(c.kind) ?? 0) + 1); }
      const xs = D.replay(hist).slots;
      for (let i = 0; i < xs.length; i++) {
        const a = xs[i]!;
        ok(a.start < a.stop, `valid range ${show(a)}`);
        for (let j = i + 1; j < xs.length; j++) {
          const b = xs[j]!;
          ok(a.id !== b.id, `unique ids ${show([a, b])}`);
          ok(a.room !== b.room || a.stop <= b.start || b.stop <= a.start, `no overlap ${show([a, b])}`);
        }
      }
      for (const u of [0, 1, 2]) ok(xs.filter((x) => x.user === n(u)).length <= 3, `limit for user ${u}`);
    }
  }
  // #149: the walks really vary: every command kind is accepted many times
  for (const k of ["book", "cancel", "reschedule"]) ok((accepted.get(k) ?? 0) >= 20, `${k} accepted ${accepted.get(k) ?? 0} times`);
});

console.log(JSON.stringify({ passed, failures }));
if (failures.length > 0) throw new Error(`${failures.length} test(s) failed`);
