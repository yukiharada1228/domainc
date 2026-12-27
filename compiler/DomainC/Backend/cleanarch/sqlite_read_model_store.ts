import type { ReadModelSnapshot, ReadModelStore, StoredReadModel } from "../../application/ports/read_model_store.js";
import { integer, text, transaction, type Codec, type SqliteDatabase } from "./sqlite.js";

/** The read model `name` (one row per aggregate, and one for its generation
once it was discarded). */
export class SqliteReadModelStore<M> implements ReadModelStore<M> {
  private readonly db: SqliteDatabase;
  private readonly name: string;
  private readonly codec: Codec<M>;

  constructor(db: SqliteDatabase, name: string, codec: Codec<M>) {
    this.db = db;
    this.name = name;
    this.codec = codec;
  }

  /** One statement: the generation and the snapshot are of the same moment. */
  async load(aggregateId: string): Promise<StoredReadModel<M>> {
    const row = this.db
      .prepare(
        "SELECT (SELECT generation FROM domainc_read_model_generations WHERE name = ? AND aggregate_id = ?) AS generation, " +
          "(SELECT position FROM domainc_read_models WHERE name = ? AND aggregate_id = ?) AS position, " +
          "(SELECT data FROM domainc_read_models WHERE name = ? AND aggregate_id = ?) AS data",
      )
      .get(this.name, aggregateId, this.name, aggregateId, this.name, aggregateId);
    const generation = absent(row, "generation") ? 0 : integer(row, "generation");
    if (absent(row, "position")) return { generation, snapshot: undefined };
    return { generation, snapshot: { model: this.codec.decode(JSON.parse(text(row, "data"))), position: integer(row, "position") } };
  }

  /** One transaction: the stored generation and position are compared, the model and its position are written in one row. */
  async save(aggregateId: string, expectedGeneration: number, expectedPosition: number, snapshot: ReadModelSnapshot<M>): Promise<boolean> {
    return transaction(this.db, () => {
      const g = this.db.prepare("SELECT generation FROM domainc_read_model_generations WHERE name = ? AND aggregate_id = ?").get(this.name, aggregateId);
      if ((g === undefined || g === null ? 0 : integer(g, "generation")) !== expectedGeneration) return false;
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

  /** One transaction: deletes the row without reading it (it may not be
  readable) and starts the next generation. */
  async discard(aggregateId: string): Promise<void> {
    transaction(this.db, () => {
      this.db.prepare("DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ?").run(this.name, aggregateId);
      this.db
        .prepare(
          "INSERT INTO domainc_read_model_generations (name, aggregate_id, generation) VALUES (?, ?, 1) " +
            "ON CONFLICT (name, aggregate_id) DO UPDATE SET generation = generation + 1",
        )
        .run(this.name, aggregateId);
    });
  }
}

function absent(row: unknown, column: string): boolean {
  if (row === undefined || row === null) return true;
  const v = (row as { readonly [column: string]: unknown })[column];
  return v === undefined || v === null;
}
