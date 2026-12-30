import type { AppendResult, Change, EventStore, EventStream, SagaChange } from "../../application/ports/event_store.js";
import { integer, text, transaction, type Codec, type SqliteDatabase } from "./sqlite.js";

export class SqliteEventStore<E> implements EventStore<E> {
  private readonly db: SqliteDatabase;
  private readonly codec: Codec<E>;

  constructor(db: SqliteDatabase, codec: Codec<E>) {
    this.db = db;
    this.codec = codec;
  }

  /** The events at versions `after + 1` .. `upTo`. */
  private events(aggregateId: string, after: number, upTo: number): E[] {
    return this.db
      .prepare("SELECT data FROM domainc_events WHERE aggregate_id = ? AND version > ? AND version <= ? ORDER BY version")
      .all(aggregateId, after, upTo)
      .map((row) => this.codec.decode(JSON.parse(text(row, "data"))));
  }

  private recorded(aggregateId: string, commandId: string): E[] | undefined {
    const row = this.db.prepare("SELECT from_version, event_count FROM domainc_appends WHERE aggregate_id = ? AND command_id = ?").get(aggregateId, commandId);
    if (row === undefined || row === null) return undefined;
    const from = integer(row, "from_version");
    return this.events(aggregateId, from, from + integer(row, "event_count"));
  }

  async load(aggregateId: string): Promise<EventStream<E>> {
    const events = this.events(aggregateId, 0, Number.MAX_SAFE_INTEGER);
    return { events, version: events.length };
  }

  /** One transaction: the command id is looked up, the version is compared,
  the events and the row of the append (with the command id, and the saga id
  if there is one) are written. */
  async append(aggregateId: string, expectedVersion: number, events: ReadonlyArray<E>, commandId?: string, sagaId?: string): Promise<AppendResult<E>> {
    return transaction(this.db, (): AppendResult<E> => {
      if (commandId !== undefined) {
        const recorded = this.recorded(aggregateId, commandId);
        if (recorded !== undefined) return { ok: false, duplicate: true, events: recorded };
        if (this.refused(aggregateId, commandId)) return { ok: false, refused: true };
      }
      const actual = integer(this.db.prepare("SELECT COUNT(*) AS n FROM domainc_events WHERE aggregate_id = ?").get(aggregateId), "n");
      if (actual !== expectedVersion) return { ok: false, actualVersion: actual };
      const insert = this.db.prepare("INSERT INTO domainc_events (aggregate_id, version, data) VALUES (?, ?, ?)");
      events.forEach((event, i) => insert.run(aggregateId, expectedVersion + i + 1, JSON.stringify(this.codec.encode(event))));
      this.db
        .prepare("INSERT INTO domainc_appends (aggregate_id, from_version, event_count, command_id) VALUES (?, ?, ?, ?)")
        .run(aggregateId, expectedVersion, events.length, commandId ?? null);
      if (sagaId !== undefined) {
        const sequence = integer(this.db.prepare("SELECT last_insert_rowid() AS sequence").get(), "sequence");
        this.db.prepare("INSERT INTO domainc_saga_appends (sequence, saga_id) VALUES (?, ?)").run(sequence, sagaId);
      }
      return { ok: true, version: expectedVersion + events.length };
    });
  }

  async findCommand(aggregateId: string, commandId: string): Promise<ReadonlyArray<E> | undefined> {
    return this.recorded(aggregateId, commandId);
  }

  private refused(aggregateId: string, commandId: string): boolean {
    const row = this.db.prepare("SELECT 1 AS found FROM domainc_refusals WHERE aggregate_id = ? AND command_id = ?").get(aggregateId, commandId);
    return row !== undefined && row !== null;
  }

  /** ADR-0067. One transaction: the command id is looked up (applied or
  refused), the version is compared, the refusal is written. */
  async refuse(aggregateId: string, expectedVersion: number, commandId: string): Promise<AppendResult<E>> {
    return transaction(this.db, (): AppendResult<E> => {
      const recorded = this.recorded(aggregateId, commandId);
      if (recorded !== undefined) return { ok: false, duplicate: true, events: recorded };
      if (this.refused(aggregateId, commandId)) return { ok: false, refused: true };
      const actual = integer(this.db.prepare("SELECT COUNT(*) AS n FROM domainc_events WHERE aggregate_id = ?").get(aggregateId), "n");
      if (actual !== expectedVersion) return { ok: false, actualVersion: actual };
      this.db.prepare("INSERT INTO domainc_refusals (aggregate_id, command_id) VALUES (?, ?)").run(aggregateId, commandId);
      return { ok: true, version: actual };
    });
  }

  async isRefused(aggregateId: string, commandId: string): Promise<boolean> {
    return this.refused(aggregateId, commandId);
  }

  /** SQLite has one writer at a time, and the sequence number is given inside
  the transaction that holds the write lock: appends become visible in the
  order of their numbers. */
  async changesSince(sequence: number): Promise<ReadonlyArray<Change>> {
    return this.db
      .prepare("SELECT sequence, aggregate_id FROM domainc_appends WHERE sequence > ? ORDER BY sequence")
      .all(sequence)
      .map((row) => ({ sequence: integer(row, "sequence"), aggregateId: text(row, "aggregate_id") }));
  }

  /** ADR-0067: the appends recorded with a saga id, with their events. */
  async sagaChangesSince(sequence: number): Promise<ReadonlyArray<SagaChange<E>>> {
    return this.db
      .prepare(
        "SELECT a.sequence, a.aggregate_id, a.from_version, a.event_count, s.saga_id FROM domainc_saga_appends s " +
          "JOIN domainc_appends a ON a.sequence = s.sequence WHERE s.sequence > ? ORDER BY s.sequence",
      )
      .all(sequence)
      .map((row) => {
        const aggregateId = text(row, "aggregate_id");
        const version = integer(row, "from_version");
        return {
          sequence: integer(row, "sequence"),
          aggregateId,
          sagaId: text(row, "saga_id"),
          version,
          events: this.events(aggregateId, version, version + integer(row, "event_count")),
        };
      });
  }
}
