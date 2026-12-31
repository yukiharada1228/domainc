// The generated SQLite gateways (ADR-0057) as subjects of the conformance
// kit: every set of stores is a new database file; `reopen` is another
// connection to the same file; the event schema fingerprints, and the schema of
// events stored without one, are checked with the gateways' checkEventSchemas
// (ADR-0062, ADR-0065).
//
// subjects(kit, load) -> { sqlite: Subject }
import { DatabaseSync } from "node:sqlite";
import { mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

export async function subjects(_kit, load) {
  const main = await load("main.js");
  const sqlite = await load("adapters", "gateways", "sqlite.js");
  const open = (path) => {
    const db = new DatabaseSync(path, { timeout: 30000 });
    const stores = main.sqliteStores(db);
    return {
      ...stores,
      reopen: async () => open(path),
      close: async () => db.close(),
      checkEventSchemas: (fingerprints) => sqlite.checkEventSchemas(db, fingerprints),
      // (the kit's storages hold no events stored without a schema: nothing to read)
      legacyEventSchema: (fingerprints, declared) => sqlite.checkEventSchemas(db, fingerprints, { declared, fits: () => false }),
    };
  };
  return { sqlite: () => open(join(mkdtempSync(join(tmpdir(), "domainc-sqlite-")), "app.db")) };
}
