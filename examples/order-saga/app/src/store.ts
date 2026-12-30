// In-memory event store: one stream per order, optimistic concurrency, and a
// global position so a relay can read every stream in append order (the
// event store is the outbox, ADR-0066). Persistence is the application's
// concern (domainc returns events as values only).

export class ConcurrencyError extends Error {
  constructor(readonly stream: string, readonly expected: number, readonly actual: number) {
    super(`stream ${stream}: expected version ${expected}, found ${actual}`);
  }
}

export type Stored<E> = { readonly position: number; readonly stream: string; readonly event: E };

export class EventStore<E> {
  readonly #streams = new Map<string, E[]>();
  readonly #log: Stored<E>[] = [];

  load(stream: string): { readonly events: ReadonlyArray<E>; readonly version: number } {
    const events = this.#streams.get(stream) ?? [];
    return { events: [...events], version: events.length };
  }

  /** All or nothing: the events and their positions are written together. */
  append(stream: string, expectedVersion: number, events: ReadonlyArray<E>): number {
    const current = this.#streams.get(stream) ?? [];
    if (current.length !== expectedVersion) throw new ConcurrencyError(stream, expectedVersion, current.length);
    this.#streams.set(stream, [...current, ...events]);
    for (const event of events) this.#log.push({ position: this.#log.length + 1, stream, event });
    return current.length + events.length;
  }

  /** Events after `position`, in append order, across streams. */
  since(position: number): ReadonlyArray<Stored<E>> {
    return this.#log.slice(position);
  }
}
