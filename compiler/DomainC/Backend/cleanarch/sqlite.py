import sqlite3
from typing import Any, Callable, NamedTuple, Protocol, Sequence, TypeVar

T = TypeVar("T")

# The tables of the gateways (the same for the TypeScript and the Python layout).
# - domainc_events: the events of every aggregate; `version` is the place of
#   an event in its stream, from 1, so the version of a stream is its number
#   of rows.
# - domainc_appends: one row per append, in the order of the appends
#   (`sequence`); which events it added, and its command id if it had one.
# - domainc_refusals: the command ids recorded as refused (ADR-0067: commands a
#   saga sends).
# - domainc_saga_appends: the saga id recorded with an append (ADR-0067), by the
#   append's sequence number.
# - domainc_saga_inputs: the inputs of every saga instance (ADR-0067), in order
#   (`position`, from 1), each with its id.
# - domainc_read_models: one row per read model and aggregate; the model and
#   its position together.
# - domainc_read_model_generations: how many times the read model of an
#   aggregate was discarded (no row: never). Kept when the read model's row is
#   removed, so that the generation never goes back (ADR-0059).
# - domainc_checkpoints: how far a dispatcher got.
# - domainc_event_schemas: the fingerprint of every event schema version a
#   layer that used the database knew (ADR-0062; see `check_event_schemas`).
SCHEMA = """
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
"""


class Connection(Protocol):
    """What the gateways need of a connection: `execute`, with every statement
    committed on its own unless a transaction was begun (`sqlite3.connect(...,
    isolation_level=None)`; `connect` below opens one)."""

    def execute(self, sql: str, parameters: Any = ..., /) -> Any: ...


def connect(path: str, timeout: float = 30.0) -> sqlite3.Connection:
    """Opens the database and creates the tables that do not exist yet. Other
    connections wait up to `timeout` seconds for the write lock. Use one
    connection per thread."""
    connection = sqlite3.connect(path, timeout=timeout, isolation_level=None, check_same_thread=False)
    create_schema(connection)
    return connection


def create_schema(connection: Connection) -> None:
    for statement in SCHEMA.split(";"):
        if statement.strip():
            connection.execute(statement)


def transaction(connection: Connection, body: Callable[[], T]) -> T:
    """Runs `body` in one transaction that holds the write lock from its start
    (BEGIN IMMEDIATE): what it reads cannot change before it writes, and its
    writes become visible together or, when it raises or the process stops, not
    at all."""
    connection.execute("BEGIN IMMEDIATE")
    try:
        result = body()
    except BaseException:
        connection.execute("ROLLBACK")
        raise
    connection.execute("COMMIT")
    return result


class EventSchemaFingerprint(NamedTuple):
    """An event schema version a layer knows (ADR-0062): its place in the
    domain's `event_schemas` (from 1), its Lean name, and its fingerprint (the
    SHA-256 of the JSON of its IR type, as in `domainc-manifest.json`)."""

    version: int
    type: str
    sha256: str


def check_event_schemas(connection: Connection, fingerprints: Sequence[EventSchemaFingerprint]) -> None:
    """Checks the event schemas recorded in the database against those of the
    layer (`fingerprints`: versions 1 to k, in order; empty for a domain that
    declares no event schemas), and records those not recorded yet. In one
    transaction; raises ValueError, recording nothing, when a version is
    recorded with another fingerprint (its type has changed since a layer used
    the database), or a version the layer does not know is recorded (a layer of
    a later schema used the database). A database without records (made before
    ADR-0062's fingerprints, or new) is accepted."""

    def body() -> None:
        rows = connection.execute("SELECT version, sha256 FROM domainc_event_schemas ORDER BY version").fetchall()
        for version, recorded in rows:
            if not 1 <= version <= len(fingerprints):
                knows = "it declares no event schemas" if not fingerprints else "it knows versions 1 to %d" % len(fingerprints)
                raise ValueError(
                    "the database records event schema version %d, which this layer does not know (%s): a layer of a later schema used it" % (version, knows)
                )
            mine = fingerprints[version - 1]
            if mine.sha256 != recorded:
                raise ValueError(
                    "event schema version %d (%s) is not the one recorded in the database: its type has changed (recorded %s, this layer %s)"
                    % (version, mine.type, recorded, mine.sha256)
                )
        for f in fingerprints:
            connection.execute("INSERT OR IGNORE INTO domainc_event_schemas (version, sha256) VALUES (?, ?)", (f.version, f.sha256))

    transaction(connection, body)
