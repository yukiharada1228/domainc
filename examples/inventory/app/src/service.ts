// Application service for one warehouse: load history, replay, decide, append.
// The domain logic (decide/evolve/replay) is the generated code.
import { EventStore } from "./store.js";

/** The slice of the generated module the service needs (both backends provide it). */
export interface InventoryDomain<State, Command, Event, DomainError> {
  decide(s: State, c: Command): { readonly _tag: "Ok"; readonly value: ReadonlyArray<Event> } | { readonly _tag: "Error"; readonly error: DomainError };
  replay(h: ReadonlyArray<Event>): State;
}

export type Outcome<State, Event, DomainError> =
  | { readonly ok: true; readonly state: State; readonly events: ReadonlyArray<Event>; readonly version: number }
  | { readonly ok: false; readonly error: DomainError };

export class WarehouseService<State, Command, Event, DomainError> {
  constructor(
    readonly domain: InventoryDomain<State, Command, Event, DomainError>,
    readonly store: EventStore<Event> = new EventStore<Event>(),
  ) {}

  handle(warehouse: string, command: Command): Outcome<State, Event, DomainError> {
    const { events, version } = this.store.load(warehouse);
    const decision = this.domain.decide(this.domain.replay(events), command);
    if (decision._tag === "Error") return { ok: false, error: decision.error };
    const newVersion = this.store.append(warehouse, version, decision.value);
    return { ok: true, state: this.domain.replay([...events, ...decision.value]), events: decision.value, version: newVersion };
  }

  state(warehouse: string): State {
    return this.domain.replay(this.store.load(warehouse).events);
  }

  history(warehouse: string): ReadonlyArray<Event> {
    return this.store.load(warehouse).events;
  }
}
