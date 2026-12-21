// The random walk shared with ../../goapp and ../../rsapp: mulberry32 (32-bit
// integer arithmetic), one seed, eight draws per step in a fixed order.
import type { Command, Nat } from "../generated/default/reservation.js";

export const SEED = 20261221;
export const WALKS = 200;
export const STEPS = 60;
export const KINDS = ["addItem", "restock", "hold", "hold", "hold", "confirm", "confirm", "cancel", "expire", "fulfill", "fulfill", "tick"] as const;
const QTY = [0, 1, 2, 5], TTL = [0, 1, 3], STOCK = [0, 4, 10];

export class Rng {
  constructor(private s: number) {}
  next(k: number): number {
    this.s = (this.s + 0x6d2b79f5) | 0;
    let t = Math.imul(this.s ^ (this.s >>> 15), 1 | this.s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) % k;
  }
}

/** The draws of one step, in trace order (outcome appended by the caller). */
export type Draw = readonly [kind: (typeof KINDS)[number], sku: number, id: number, who: number, qty: number, ttl: number, stock: number, n: number];

export function draw(r: Rng): Draw {
  const sku = r.next(3), id = r.next(6), who = r.next(3), qty = QTY[r.next(QTY.length)]!, ttl = TTL[r.next(TTL.length)]!;
  const stock = STOCK[r.next(STOCK.length)]!, n = r.next(3), kind = KINDS[r.next(KINDS.length)]!;
  return [kind, sku, id, who, qty, ttl, stock, n];
}

const nat = (x: number) => BigInt(x) as Nat;

export function command([kind, sku, id, who, qty, ttl, stock, n]: Draw): Command {
  switch (kind) {
    case "addItem": return { kind, sku: nat(sku), stock: nat(stock) };
    case "restock": return { kind, sku: nat(sku), qty: nat(qty) };
    case "hold": return { kind, id: nat(id), sku: nat(sku), customer: nat(who), qty: nat(qty), ttl: nat(ttl) };
    case "tick": return { kind, n: nat(n) };
    default: return { kind, id: nat(id) };
  }
}
