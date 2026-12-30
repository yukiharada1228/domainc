
/** What the gateways need of a SQLite handle. `DatabaseSync` of `node:sqlite`
has this shape, and so does a `better-sqlite3` database; the layout imports
neither. Open the handle with a busy timeout (other connections wait for the
write lock instead of failing at once). */
export interface SqliteDatabase {
  exec(sql: string): void;
  prepare(sql: string): SqliteStatement;
}

export type SqliteValue = null | number | bigint | string;

export interface SqliteStatement {
  run(...params: SqliteValue[]): unknown;
  get(...params: SqliteValue[]): unknown;
  all(...params: SqliteValue[]): unknown[];
}

/** How a value is stored: `encode` to something `JSON.stringify` accepts, `decode` back. */
export interface Codec<T> {
  encode(value: T): unknown;
  decode(json: unknown): T;
}

/** The tables of the gateways (the same for the TypeScript and the Python layout).
- domainc_events: the events of every aggregate; `version` is the place of
  an event in its stream, from 1, so the version of a stream is its number of
  rows.
- domainc_appends: one row per append, in the order of the appends
  (`sequence`); which events it added, and its command id if it had one.
- domainc_refusals: the command ids recorded as refused (ADR-0067: commands a
  saga sends).
- domainc_saga_appends: the saga id recorded with an append (ADR-0067), by the
  append's sequence number.
- domainc_saga_inputs: the inputs of every saga instance (ADR-0067), in order
  (`position`, from 1), each with its id.
- domainc_read_models: one row per read model and aggregate; the model and
  its position together.
- domainc_read_model_generations: how many times the read model of an
  aggregate was discarded (no row: never). Kept when the read model's row is
  removed, so that the generation never goes back (ADR-0059).
- domainc_checkpoints: how far a dispatcher got.
- domainc_event_schemas: the fingerprint of every event schema version a
  layer that used the database knew (ADR-0062; see `checkEventSchemas`). */
export const SCHEMA = `
CREATE TABLE IF NOT EXISTS domainc_appends (
  sequence INTEGER PRIMARY KEY AUTOINCREMENT,
  aggregate_id TEXT NOT NULL,
  from_version INTEGER NOT NULL,
  event_count INTEGER NOT NULL,
  command_id TEXT,
  UNIQUE (aggregate_id, command_id)
);
CREATE TABLE IF NOT EXISTS domainc_refusals (
  aggregate_id TEXT NOT NULL,
  command_id TEXT NOT NULL,
  PRIMARY KEY (aggregate_id, command_id)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_saga_appends (
  sequence INTEGER PRIMARY KEY,
  saga_id TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS domainc_saga_inputs (
  saga_id TEXT NOT NULL,
  position INTEGER NOT NULL,
  input_id TEXT NOT NULL,
  data TEXT NOT NULL,
  PRIMARY KEY (saga_id, position),
  UNIQUE (saga_id, input_id)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_events (
  aggregate_id TEXT NOT NULL,
  version INTEGER NOT NULL,
  data TEXT NOT NULL,
  PRIMARY KEY (aggregate_id, version)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_read_models (
  name TEXT NOT NULL,
  aggregate_id TEXT NOT NULL,
  position INTEGER NOT NULL,
  data TEXT NOT NULL,
  PRIMARY KEY (name, aggregate_id)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_read_model_generations (
  name TEXT NOT NULL,
  aggregate_id TEXT NOT NULL,
  generation INTEGER NOT NULL,
  PRIMARY KEY (name, aggregate_id)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_checkpoints (
  name TEXT PRIMARY KEY,
  sequence INTEGER NOT NULL
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_event_schemas (
  version INTEGER PRIMARY KEY,
  sha256 TEXT NOT NULL
) WITHOUT ROWID;
`;

/** Creates the tables that do not exist yet. */
export function createSchema(db: SqliteDatabase): void {
  db.exec(SCHEMA);
}

/** Runs `body` in one transaction that holds the write lock from its start
(BEGIN IMMEDIATE): what it reads cannot change before it writes, and its
writes become visible together or, when it throws or the process stops, not
at all. */
export function transaction<T>(db: SqliteDatabase, body: () => T): T {
  db.exec("BEGIN IMMEDIATE");
  let result: T;
  try {
    result = body();
  } catch (e) {
    db.exec("ROLLBACK");
    throw e;
  }
  db.exec("COMMIT");
  return result;
}

/** An event schema version a layer knows (ADR-0062): its place in the
domain's `event_schemas` (from 1), its Lean name, and its fingerprint (the
SHA-256 of the JSON of its IR type, as in `domainc-manifest.json`). */
export interface EventSchemaFingerprint {
  readonly version: number;
  readonly type: string;
  readonly sha256: string;
}

/** Checks the event schemas recorded in the database against those of the
layer (`fingerprints`: versions 1 to k, in order; empty for a domain that
declares no event schemas), and records those not recorded yet. In one
transaction; throws, recording nothing, when a version is recorded with
another fingerprint (its type has changed since a layer used the database),
or a version the layer does not know is recorded (a layer of a later schema
used the database). A database without records (made before ADR-0062's
fingerprints, or new) is accepted. */
export function checkEventSchemas(db: SqliteDatabase, fingerprints: ReadonlyArray<EventSchemaFingerprint>): void {
  transaction(db, () => {
    for (const row of db.prepare("SELECT version, sha256 FROM domainc_event_schemas ORDER BY version").all()) {
      const version = integer(row, "version");
      const recorded = text(row, "sha256");
      const mine = fingerprints[version - 1];
      if (mine === undefined) {
        throw new Error(
          `the database records event schema version ${version}, which this layer does not know (${fingerprints.length === 0 ? "it declares no event schemas" : `it knows versions 1 to ${fingerprints.length}`}): a layer of a later schema used it`,
        );
      }
      if (mine.sha256 !== recorded) {
        throw new Error(`event schema version ${version} (${mine.type}) is not the one recorded in the database: its type has changed (recorded ${recorded}, this layer ${mine.sha256})`);
      }
    }
    const insert = db.prepare("INSERT OR IGNORE INTO domainc_event_schemas (version, sha256) VALUES (?, ?)");
    for (const f of fingerprints) insert.run(f.version, f.sha256);
  });
}

/** An integer column of a row (a driver may return it as a bigint). */
export function integer(row: unknown, column: string): number {
  const v = (row as { readonly [column: string]: unknown })[column];
  if (typeof v !== "number" && typeof v !== "bigint") throw new Error(`SQLite: column ${column} is not an integer`);
  return Number(v);
}

export function text(row: unknown, column: string): string {
  const v = (row as { readonly [column: string]: unknown })[column];
  if (typeof v !== "string") throw new Error(`SQLite: column ${column} is not text`);
  return v;
}
