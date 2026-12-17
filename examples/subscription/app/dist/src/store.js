// In-memory event store with optimistic concurrency. Persistence is the
// application's concern (domainc returns events as values only).
export class ConcurrencyError extends Error {
    stream;
    expected;
    actual;
    constructor(stream, expected, actual) {
        super(`stream ${stream}: expected version ${expected}, found ${actual}`);
        this.stream = stream;
        this.expected = expected;
        this.actual = actual;
    }
}
export class EventStore {
    #streams = new Map();
    load(stream) {
        const events = this.#streams.get(stream) ?? [];
        return { events: [...events], version: events.length };
    }
    append(stream, expectedVersion, events) {
        const current = this.#streams.get(stream) ?? [];
        if (current.length !== expectedVersion)
            throw new ConcurrencyError(stream, expectedVersion, current.length);
        const next = [...current, ...events];
        this.#streams.set(stream, next);
        return next.length;
    }
}
