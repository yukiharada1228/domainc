// Application service: load history, replay, decide, append.
// The domain logic (decide/evolve/replay/netRevenue) is the generated code.
import { EventStore } from "./store.js";

/** The slice of the generated module the service needs (both backends provide it). */
export interface SubscriptionDomain<Sub, Command, Event, DomainError> {
  decide(s: Sub, c: Command): { readonly _tag: "Ok"; readonly value: ReadonlyArray<Event> } | { readonly _tag: "Error"; readonly error: DomainError };
  replay(h: ReadonlyArray<Event>): Sub;
  netRevenue(h: ReadonlyArray<Event>): bigint;
}

export type Outcome<Sub, Event, DomainError> =
  | { readonly ok: true; readonly state: Sub; readonly events: ReadonlyArray<Event>; readonly version: number }
  | { readonly ok: false; readonly error: DomainError };

export class SubscriptionService<Sub, Command, Event, DomainError> {
  constructor(
    readonly domain: SubscriptionDomain<Sub, Command, Event, DomainError>,
    readonly store: EventStore<Event> = new EventStore<Event>(),
  ) {}

  handle(id: string, command: Command): Outcome<Sub, Event, DomainError> {
    const { events, version } = this.store.load(id);
    const decision = this.domain.decide(this.domain.replay(events), command);
    if (decision._tag === "Error") return { ok: false, error: decision.error };
    const newVersion = this.store.append(id, version, decision.value);
    return { ok: true, state: this.domain.replay([...events, ...decision.value]), events: decision.value, version: newVersion };
  }

  state(id: string): Sub {
    return this.domain.replay(this.store.load(id).events);
  }

  netRevenue(id: string): bigint {
    return this.domain.netRevenue(this.store.load(id).events);
  }
}
