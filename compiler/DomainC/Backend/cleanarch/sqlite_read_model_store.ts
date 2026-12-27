import type { ReadModelSnapshot, ReadModelStore } from "../../application/ports/read_model_store.js";
import { integer, text, transaction, type Codec, type SqliteDatabase } from "./sqlite.js";

/** The read model `name` (one row per aggregate). */
export class SqliteReadModelStore<M> implements ReadModelStore<M> {
  private readonly db: SqliteDatabase;
  private readonly name: string;
  private readonly codec: Codec<M>;

  constructor(db: SqliteDatabase, name: string, codec: Codec<M>) {
    this.db = db;
    this.name = name;
    this.codec = codec;
  }

  async load(aggregateId: string): Promise<ReadModelSnapshot<M> | undefined> {
    const row = this.db.prepare("SELECT position, data FROM domainc_read_models WHERE name = ? AND aggregate_id = ?").get(this.name, aggregateId);
    if (row === undefined || row === null) return undefined;
    return { model: this.codec.decode(JSON.parse(text(row, "data"))), position: integer(row, "position") };
  }

  /** One transaction: the stored position is compared, the model and its position are written in one row. */
  async save(aggregateId: string, expectedPosition: number, snapshot: ReadModelSnapshot<M>): Promise<boolean> {
    return transaction(this.db, () => {
      const row = this.db.prepare("SELECT position FROM domainc_read_models WHERE name = ? AND aggregate_id = ?").get(this.name, aggregateId);
      const stored = row === undefined || row === null ? 0 : integer(row, "position");
      if (stored !== expectedPosition) return false;
      this.db
        .prepare(
          "INSERT INTO domainc_read_models (name, aggregate_id, position, data) VALUES (?, ?, ?, ?) " +
            "ON CONFLICT (name, aggregate_id) DO UPDATE SET position = excluded.position, data = excluded.data",
        )
        .run(this.name, aggregateId, snapshot.position, JSON.stringify(this.codec.encode(snapshot.model)));
      return true;
    });
  }

  /** Deletes the row without reading it (it may not be readable). */
  async discard(aggregateId: string): Promise<void> {
    this.db.prepare("DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ?").run(this.name, aggregateId);
  }
}
