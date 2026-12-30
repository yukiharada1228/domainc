// The orchestrator and the relay. The decisions (decide/evolve/replay) and the
// mapping from events to requests (outgoing) are the generated code; this file
// only loads, appends and delivers.
import { EventStore } from "./store.js";

/** The slice of the generated module the app needs (both backends provide it). */
export interface SagaDomain<State, Command, Event, DomainError, Outgoing> {
  decide(s: State, c: Command): { readonly _tag: "Ok"; readonly value: ReadonlyArray<Event> } | { readonly _tag: "Error"; readonly error: DomainError };
  replay(h: ReadonlyArray<Event>): State;
  outgoing(e: Event): { readonly _tag: "None" } | { readonly _tag: "Some"; readonly value: Outgoing };
}

export type Outcome<Event, DomainError> =
  | { readonly ok: true; readonly events: ReadonlyArray<Event> }
  | { readonly ok: false; readonly error: DomainError };

/** Handles `start` and the participants' replies: load, replay, decide, append. */
export class Orchestrator<State, Command, Event, DomainError, Outgoing> {
  constructor(
    readonly domain: SagaDomain<State, Command, Event, DomainError, Outgoing>,
    readonly store: EventStore<Event> = new EventStore<Event>(),
  ) {}

  handle(order: string, command: Command): Outcome<Event, DomainError> {
    const { events, version } = this.store.load(order);
    const decision = this.domain.decide(this.domain.replay(events), command);
    if (decision._tag === "Error") return { ok: false, error: decision.error };
    this.store.append(order, version, decision.value);
    return { ok: true, events: decision.value };
  }

  state(order: string): State {
    return this.domain.replay(this.store.load(order).events);
  }

  history(order: string): ReadonlyArray<Event> {
    return this.store.load(order).events;
  }
}

/** A request to a participant. `id` (the event's position) lets the
 *  participant drop a request delivered again. */
export type Envelope<Outgoing> = { readonly id: number; readonly order: string; readonly request: Outgoing };

/** Reads the event store from a checkpoint and sends each request. The
 *  checkpoint is saved after sending, so a crash in between sends again:
 *  delivery is at least once. */
export class Relay<State, Command, Event, DomainError, Outgoing> {
  checkpoint = 0;
  constructor(
    readonly domain: SagaDomain<State, Command, Event, DomainError, Outgoing>,
    readonly store: EventStore<Event>,
    readonly send: (m: Envelope<Outgoing>) => void,
  ) {}

  /** One pass. With `crashAfter`, stops right after sending that many
   *  requests, before saving the checkpoint (a crash). Returns the number sent. */
  pump(crashAfter?: number): number {
    let sent = 0;
    let at = this.checkpoint;
    for (const { position, stream, event } of this.store.since(this.checkpoint)) {
      const r = this.domain.outgoing(event);
      if (r._tag === "Some") {
        this.send({ id: position, order: stream, request: r.value });
        sent++;
        if (sent === crashAfter) return sent;
      }
      at = position;
    }
    this.checkpoint = at;
    return sent;
  }
}
