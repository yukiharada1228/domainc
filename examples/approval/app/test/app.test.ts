// Scenario and property tests for the approval app. Self-contained (no test
// framework, no Node type definitions): failures throw, so `node` exits non-zero.
import * as D from "../generated/default/approval.js";
import * as V from "../generated/verified/approval.js";
import { WorkflowService } from "../src/service.js";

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
  submit: (id: number, applicant: number, amount: number): D.Command => ({ kind: "submit", id: n(id), applicant: n(applicant), amount: n(amount) }),
  approve: (id: number, approver: number): D.Command => ({ kind: "approve", id: n(id), approver: n(approver) }),
  sendBack: (id: number): D.Command => ({ kind: "sendBack", id: n(id) }),
  resubmit: (id: number, amount: number): D.Command => ({ kind: "resubmit", id: n(id), amount: n(amount) }),
  withdraw: (id: number): D.Command => ({ kind: "withdraw", id: n(id) }),
  finalize: (id: number): D.Command => ({ kind: "finalize", id: n(id) }),
};
const refused = (error: D.Approval_Error) => ({ ok: false, error }) as never;
const req = (s: D.State, id: number) => s.requests.find((r) => r.id === n(id));
const required = (amount: bigint) => (amount < 100000n ? 1 : 2);

const backends = [
  { name: "default", svc: () => new WorkflowService(D) },
  { name: "verified", svc: () => new WorkflowService(V) },
] as const;

for (const { name, svc } of backends) {
  test(`${name}: a small expense needs one approval`, () => {
    const w = svc();
    ok(w.handle("sales", C.submit(1, 10, 99999)).ok, "submit");
    eq(w.handle("sales", C.finalize(1)), refused("insufficientApprovals"), "no approval yet");
    const r = w.handle("sales", C.approve(1, 20));
    if (!r.ok) throw new Error("approve refused");
    eq(r.events, [{ kind: "approved", id: n(1), approver: n(20) }], "approved event");
    ok(w.handle("sales", C.finalize(1)).ok, "finalize with one approval");
    eq(req(w.state("sales"), 1)?.status, "finalized", "status");
  });

  test(`${name}: a large expense needs two different approvers, never the applicant`, () => {
    const w = svc();
    w.handle("sales", C.submit(1, 10, 100000));
    eq(w.handle("sales", C.approve(1, 10)), refused("selfApproval"), "applicant approves own request");
    ok(w.handle("sales", C.approve(1, 20)).ok, "first approval");
    eq(w.handle("sales", C.approve(1, 20)), refused("alreadyApproved"), "same approver twice");
    eq(w.handle("sales", C.finalize(1)), refused("insufficientApprovals"), "one of two approvals");
    ok(w.handle("sales", C.approve(1, 30)).ok, "second approval");
    ok(w.handle("sales", C.finalize(1)).ok, "finalize with two approvals");
  });

  test(`${name}: sending back voids approvals; resubmission is reviewed again`, () => {
    const w = svc();
    w.handle("sales", C.submit(1, 10, 150000));
    w.handle("sales", C.approve(1, 20));
    w.handle("sales", C.approve(1, 30));
    ok(w.handle("sales", C.sendBack(1)).ok, "send back");
    eq(req(w.state("sales"), 1)?.approvals, [], "approvals voided");
    eq(w.handle("sales", C.approve(1, 40)), refused("notPending"), "a returned request cannot be approved");
    eq(w.handle("sales", C.finalize(1)), refused("notPending"), "nor finalized");
    eq(w.handle("sales", C.resubmit(1, 0)), refused("badAmount"), "zero amount");
    ok(w.handle("sales", C.resubmit(1, 50000)).ok, "resubmit with a smaller amount");
    eq(w.handle("sales", C.resubmit(1, 50000)), refused("notReturned"), "only returned requests are resubmitted");
    ok(w.handle("sales", C.approve(1, 20)).ok, "approved again by an earlier approver");
    ok(w.handle("sales", C.finalize(1)).ok, "now one approval suffices");
  });

  test(`${name}: finalized and withdrawn requests are closed`, () => {
    const w = svc();
    w.handle("sales", C.submit(1, 10, 10));
    w.handle("sales", C.approve(1, 20));
    w.handle("sales", C.finalize(1));
    for (const c of [C.submit(1, 11, 5), C.approve(1, 30), C.sendBack(1), C.resubmit(1, 5), C.withdraw(1), C.finalize(1)]) {
      ok(!w.handle("sales", c).ok, `finalized request accepts ${c.kind}`);
    }
    w.handle("sales", C.submit(2, 10, 10));
    ok(w.handle("sales", C.withdraw(2)).ok, "withdraw a pending request");
    eq(w.handle("sales", C.withdraw(2)), refused("closed"), "withdrawn twice");
    eq(w.handle("sales", C.approve(9, 20)), refused("unknownRequest"), "unknown id");
    eq(w.handle("sales", C.submit(3, 10, 0)), refused("badAmount"), "zero amount");
  });
}

// #115: one helper serves both backends' states.
const pendingCount = (s: D.State) => s.requests.filter((r) => r.status === "pending").length;
eq(pendingCount(V.replay([])), 0, "both backends share types");

// Random walks: the proved invariants hold on every reachable state, and both
// backends compute the same decisions and states.
test("random walks: no double or self approval, quorum when finalized, unique ids, backend agreement", () => {
  // mulberry32 (32-bit integer arithmetic; see #149)
  let seed = 20261220;
  const rnd = (k: number) => {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) % k;
  };
  const accepted = new Map<string, number>();
  const amounts = [0, 1, 99999, 100000, 250000];
  for (let walk = 0; walk < 200; walk++) {
    let hist: D.Event[] = [];
    for (let step = 0; step < 40; step++) {
      const id = rnd(4), who = rnd(4), amount = amounts[rnd(amounts.length)]!;
      const cs = [C.submit(id, who, amount), C.approve(id, who), C.approve(id, who), C.sendBack(id), C.resubmit(id, amount), C.withdraw(id), C.finalize(id), C.finalize(id)];
      const c = cs[rnd(cs.length)]!;
      const sd = D.replay(hist), sv = V.replay(hist);
      eq(sd, sv, "states agree");
      const rd = D.decide(sd, c), rv = V.decide(sv, c);
      eq(rd, rv, "decisions agree");
      if (rd._tag === "Ok") {
        accepted.set(c.kind, (accepted.get(c.kind) ?? 0) + 1);
        if (c.kind === "sendBack") ok(rd.value.length === 1, "one event");
        hist = [...hist, ...rd.value];
      }
      const rs = D.replay(hist).requests;
      eq(new Set(rs.map((r) => r.id)).size, rs.length, "unique ids");
      for (const r of rs) {
        eq(new Set(r.approvals).size, r.approvals.length, `no double approval ${show(r)}`);
        ok(!r.approvals.includes(r.applicant), `no self approval ${show(r)}`);
        if (r.status === "finalized") ok(r.approvals.length >= required(r.amount), `quorum ${show(r)}`);
        if (r.status === "returned") eq(r.approvals.length, 0, `returned requests hold no approvals ${show(r)}`);
      }
    }
  }
  // the walks really vary: every command kind is accepted many times
  for (const k of ["submit", "approve", "sendBack", "resubmit", "withdraw", "finalize"]) ok((accepted.get(k) ?? 0) >= 20, `${k} accepted ${accepted.get(k) ?? 0} times`);
});

console.log(JSON.stringify({ passed, failures }));
if (failures.length > 0) throw new Error(`${failures.length} test(s) failed`);
