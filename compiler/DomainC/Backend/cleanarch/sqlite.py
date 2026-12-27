import sqlite3
from typing import Any, Callable, Protocol, TypeVar

T = TypeVar("T")

# The tables of the gateways (the same for the TypeScript and the Python layout).
# - domainc_events: the events of every aggregate; `version` is the place of
#   an event in its stream, from 1, so the version of a stream is its number
#   of rows.
# - domainc_appends: one row per append, in the order of the appends
#   (`sequence`); which events it added, and its command id if it had one.
# - domainc_read_models: one row per read model and aggregate; the model and
#   its position together.
# - domainc_read_model_generations: how many times the read model of an
#   aggregate was discarded (no row: never). Kept when the read model's row is
#   removed, so that the generation never goes back (ADR-0059).
# - domainc_checkpoints: how far a dispatcher got.
SCHEMA = """
CREATE TABLE IF NOT EXISTS domainc_appends (
  sequence INTEGER PRIMARY KEY AUTOINCREMENT,
  aggregate_id TEXT NOT NULL,
  from_version INTEGER NOT NULL,
  event_count INTEGER NOT NULL,
  command_id TEXT,
  UNIQUE (aggregate_id, command_id)
);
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
