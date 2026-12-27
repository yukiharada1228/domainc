import type { CheckpointStore } from "../../application/ports/checkpoint_store.js";
import { integer, type SqliteDatabase } from "./sqlite.js";

export class SqliteCheckpointStore implements CheckpointStore {
  private readonly db: SqliteDatabase;

  constructor(db: SqliteDatabase) {
    this.db = db;
  }

  async load(name: string): Promise<number> {
    const row = this.db.prepare("SELECT sequence FROM domainc_checkpoints WHERE name = ?").get(name);
    return row === undefined || row === null ? 0 : integer(row, "sequence");
  }

  async save(name: string, sequence: number): Promise<void> {
    this.db.prepare("INSERT INTO domainc_checkpoints (name, sequence) VALUES (?, ?) ON CONFLICT (name) DO UPDATE SET sequence = excluded.sequence").run(name, sequence);
  }
}
