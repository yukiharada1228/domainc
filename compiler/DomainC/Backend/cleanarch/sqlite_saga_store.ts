import type { RecordResult, SagaInput, SagaStore, SagaStream } from "../../application/ports/saga_store.js";
import { integer, text, transaction, type Codec, type SqliteDatabase } from "./sqlite.js";

/** The inputs of every saga instance in the table `domainc_saga_inputs`
(ADR-0067), in the same database file as the participants' tables or another. */
export class SqliteSagaStore<I> implements SagaStore<I> {
  private readonly db: SqliteDatabase;
  private readonly codec: Codec<I>;

  constructor(db: SqliteDatabase, codec: Codec<I>) {
    this.db = db;
    this.codec = codec;
  }

  async load(sagaId: string): Promise<SagaStream<I>> {
    const inputs: SagaInput<I>[] = this.db
      .prepare("SELECT input_id, data FROM domainc_saga_inputs WHERE saga_id = ? ORDER BY position")
      .all(sagaId)
      .map((row) => ({ id: text(row, "input_id"), input: this.codec.decode(JSON.parse(text(row, "data"))) }));
    return { inputs, version: inputs.length };
  }

  /** One transaction: the input id is looked up, the version is compared, the
  input is written. */
  async record(sagaId: string, expectedVersion: number, inputId: string, input: I): Promise<RecordResult> {
    return transaction(this.db, (): RecordResult => {
      const found = this.db.prepare("SELECT 1 AS found FROM domainc_saga_inputs WHERE saga_id = ? AND input_id = ?").get(sagaId, inputId);
      if (found !== undefined && found !== null) return { ok: false, duplicate: true };
      const actual = integer(this.db.prepare("SELECT COUNT(*) AS n FROM domainc_saga_inputs WHERE saga_id = ?").get(sagaId), "n");
      if (actual !== expectedVersion) return { ok: false, actualVersion: actual };
      this.db
        .prepare("INSERT INTO domainc_saga_inputs (saga_id, position, input_id, data) VALUES (?, ?, ?, ?)")
        .run(sagaId, actual + 1, inputId, JSON.stringify(this.codec.encode(input)));
      return { ok: true, version: actual + 1 };
    });
  }
}
