// Simulated participants. Each owns its data (no shared database) and answers
// a request with a reply to the orchestrator. A request delivered again (same
// id) gets the same reply again and changes nothing: participants must be
// idempotent, because the relay delivers at least once.
import type { Command, Nat, Outgoing } from "../generated/default/saga.js";
import type { Envelope } from "./saga.js";

export type Reply = (order: string, c: Command) => void;

abstract class Participant {
  readonly #answered = new Map<number, Command>();
  constructor(readonly reply: Reply) {}

  receive(m: Envelope<Outgoing>): void {
    const again = this.#answered.get(m.id);
    if (again !== undefined) { this.reply(m.order, again); return; }
    const c = this.handle(m.order, m.request);
    if (c === undefined) return;
    this.#answered.set(m.id, c);
    this.reply(m.order, c);
  }

  protected abstract handle(order: string, r: Outgoing): Command | undefined;
}

export class Inventory extends Participant {
  readonly reserved = new Map<string, bigint>();
  constructor(public available: bigint, reply: Reply) { super(reply); }

  protected handle(order: string, r: Outgoing): Command | undefined {
    switch (r.kind) {
      case "reserveStock":
        if (r.qty > this.available) return { kind: "stockRejected" };
        this.available -= r.qty;
        this.reserved.set(order, (this.reserved.get(order) ?? 0n) + r.qty);
        return { kind: "stockReserved" };
      case "releaseStock":
        this.available += r.qty;
        this.reserved.set(order, (this.reserved.get(order) ?? 0n) - r.qty);
        return { kind: "stockReleased" };
      case "ship":
        // shipping takes the reserved goods out of the warehouse
        this.reserved.set(order, (this.reserved.get(order) ?? 0n) - r.qty);
        return { kind: "shipped" };
      default:
        return undefined;
    }
  }
}

export class Payment extends Participant {
  readonly charged = new Map<string, bigint>();
  constructor(readonly limit: bigint, reply: Reply) { super(reply); }

  protected handle(order: string, r: Outgoing): Command | undefined {
    if (r.kind !== "charge") return undefined;
    if (r.amount > this.limit) return { kind: "paymentFailed" };
    this.charged.set(order, (this.charged.get(order) ?? 0n) + r.amount);
    return { kind: "paymentSucceeded" };
  }
}

export const n = (x: number) => BigInt(x) as Nat;
