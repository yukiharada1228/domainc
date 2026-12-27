// The generated SQLite gateways (ADR-0057) as subjects of the conformance
// kit: every set of stores is a new database file; `reopen` is another
// connection to the same file.
//
// subjects(kit, load) -> { sqlite: Subject }
import { DatabaseSync } from "node:sqlite";
import { mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

export async function subjects(_kit, load) {
  const main = await load("main.js");
  const open = (path) => {
    const db = new DatabaseSync(path, { timeout: 30000 });
    const stores = main.sqliteStores(db);
    return {
      ...stores,
      ...(stores.readModels === undefined ? {} : { clearReadModels: async () => void db.exec("DELETE FROM domainc_read_models") }),
      reopen: async () => open(path),
      close: async () => db.close(),
    };
  };
  return { sqlite: () => open(join(mkdtempSync(join(tmpdir(), "domainc-sqlite-")), "app.db")) };
}
