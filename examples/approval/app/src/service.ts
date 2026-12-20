// Application service for one department's approval workflow: load history,
// replay, decide, append. The rules (decide/evolve/replay) are generated code.
import { EventStore } from "./store.js";

/** The slice of the generated module the service needs (both backends provide it). */
export interface ApprovalDomain<State, Command, Event, DomainError> {
  decide(s: State, c: Command): { readonly _tag: "Ok"; readonly value: ReadonlyArray<Event> } | { readonly _tag: "Error"; readonly error: DomainError };
  replay(h: ReadonlyArray<Event>): State;
}

export type Outcome<State, Event, DomainError> =
  | { readonly ok: true; readonly state: State; readonly events: ReadonlyArray<Event>; readonly version: number }
  | { readonly ok: false; readonly error: DomainError };

export class WorkflowService<State, Command, Event, DomainError> {
  constructor(
    readonly domain: ApprovalDomain<State, Command, Event, DomainError>,
    readonly store: EventStore<Event> = new EventStore<Event>(),
  ) {}

  handle(department: string, command: Command): Outcome<State, Event, DomainError> {
    const { events, version } = this.store.load(department);
    const decision = this.domain.decide(this.domain.replay(events), command);
    if (decision._tag === "Error") return { ok: false, error: decision.error };
    const newVersion = this.store.append(department, version, decision.value);
    return { ok: true, state: this.domain.replay([...events, ...decision.value]), events: decision.value, version: newVersion };
  }

  state(department: string): State {
    return this.domain.replay(this.store.load(department).events);
  }
}
