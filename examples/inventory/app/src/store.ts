// In-memory event store with optimistic concurrency. Persistence is the
// application's concern (domainc returns events as values only).

export class ConcurrencyError extends Error {
  constructor(readonly stream: string, readonly expected: number, readonly actual: number) {
    super(`stream ${stream}: expected version ${expected}, found ${actual}`);
  }
}

export class EventStore<E> {
  readonly #streams = new Map<string, E[]>();

  load(stream: string): { readonly events: ReadonlyArray<E>; readonly version: number } {
    const events = this.#streams.get(stream) ?? [];
    return { events: [...events], version: events.length };
  }

  append(stream: string, expectedVersion: number, events: ReadonlyArray<E>): number {
    const current = this.#streams.get(stream) ?? [];
    if (current.length !== expectedVersion) throw new ConcurrencyError(stream, expectedVersion, current.length);
    const next = [...current, ...events];
    this.#streams.set(stream, next);
    return next.length;
  }
}
