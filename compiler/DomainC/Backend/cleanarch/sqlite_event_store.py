import json
from typing import Any, Callable, Generic, Optional, Sequence, Tuple, TypeVar

from ...application.ports.event_store import Appended, AppendResult, Change, Duplicate, EventStream, Refused, SagaChange, VersionConflict
from .sqlite import Connection, transaction

E = TypeVar("E")


class SqliteEventStore(Generic[E]):
    """`encode` turns an event into something `json.dumps` accepts, `decode` back."""

    def __init__(self, connection: Connection, encode: Callable[[E], Any], decode: Callable[[Any], E]) -> None:
        self._connection = connection
        self._encode = encode
        self._decode = decode

    def _events(self, aggregate_id: str, after: int, up_to: int) -> Tuple[E, ...]:
        """The events at versions `after + 1` .. `up_to`."""
        rows = self._connection.execute(
            "SELECT data FROM domainc_events WHERE aggregate_id = ? AND version > ? AND version <= ? ORDER BY version",
            (aggregate_id, after, up_to),
        ).fetchall()
        return tuple(self._decode(json.loads(row[0])) for row in rows)

    def _recorded(self, aggregate_id: str, command_id: str) -> Optional[Tuple[E, ...]]:
        row = self._connection.execute(
            "SELECT from_version, event_count FROM domainc_appends WHERE aggregate_id = ? AND command_id = ?", (aggregate_id, command_id)
        ).fetchone()
        return None if row is None else self._events(aggregate_id, row[0], row[0] + row[1])

    def load(self, aggregate_id: str) -> EventStream[E]:
        events = self._events(aggregate_id, 0, 2**62)
        return EventStream(events, len(events))

    def append(
        self, aggregate_id: str, expected_version: int, events: Sequence[E], command_id: Optional[str] = None, saga_id: Optional[str] = None
    ) -> AppendResult:
        """One transaction: the command id is looked up, the version is compared,
        the events and the row of the append (with the command id, and the saga
        id if there is one) are written."""

        def body() -> AppendResult:
            if command_id is not None:
                recorded = self._recorded(aggregate_id, command_id)
                if recorded is not None:
                    return Duplicate(recorded)
                if self._refused(aggregate_id, command_id):
                    return Refused()
            actual = self._connection.execute("SELECT COUNT(*) FROM domainc_events WHERE aggregate_id = ?", (aggregate_id,)).fetchone()[0]
            if actual != expected_version:
                return VersionConflict(actual)
            for i, event in enumerate(events):
                self._connection.execute(
                    "INSERT INTO domainc_events (aggregate_id, version, data) VALUES (?, ?, ?)",
                    (aggregate_id, expected_version + i + 1, json.dumps(self._encode(event))),
                )
            cursor = self._connection.execute(
                "INSERT INTO domainc_appends (aggregate_id, from_version, event_count, command_id) VALUES (?, ?, ?, ?)",
                (aggregate_id, expected_version, len(events), command_id),
            )
            if saga_id is not None:
                self._connection.execute("INSERT INTO domainc_saga_appends (sequence, saga_id) VALUES (?, ?)", (cursor.lastrowid, saga_id))
            return Appended(expected_version + len(events))

        return transaction(self._connection, body)

    def find_command(self, aggregate_id: str, command_id: str) -> Optional[Sequence[E]]:
        return self._recorded(aggregate_id, command_id)

    def _refused(self, aggregate_id: str, command_id: str) -> bool:
        row = self._connection.execute(
            "SELECT 1 FROM domainc_refusals WHERE aggregate_id = ? AND command_id = ?", (aggregate_id, command_id)
        ).fetchone()
        return row is not None

    def refuse(self, aggregate_id: str, expected_version: int, command_id: str) -> AppendResult:
        """ADR-0067. One transaction: the command id is looked up (applied or
        refused), the version is compared, the refusal is written."""

        def body() -> AppendResult:
            recorded = self._recorded(aggregate_id, command_id)
            if recorded is not None:
                return Duplicate(recorded)
            if self._refused(aggregate_id, command_id):
                return Refused()
            actual = self._connection.execute("SELECT COUNT(*) FROM domainc_events WHERE aggregate_id = ?", (aggregate_id,)).fetchone()[0]
            if actual != expected_version:
                return VersionConflict(actual)
            self._connection.execute("INSERT INTO domainc_refusals (aggregate_id, command_id) VALUES (?, ?)", (aggregate_id, command_id))
            return Appended(actual)

        return transaction(self._connection, body)

    def is_refused(self, aggregate_id: str, command_id: str) -> bool:
        return self._refused(aggregate_id, command_id)

    def changes_since(self, sequence: int) -> Sequence[Change]:
        """SQLite has one writer at a time, and the sequence number is given inside
        the transaction that holds the write lock: appends become visible in the
        order of their numbers."""
        rows = self._connection.execute("SELECT sequence, aggregate_id FROM domainc_appends WHERE sequence > ? ORDER BY sequence", (sequence,)).fetchall()
        return tuple(Change(row[0], row[1]) for row in rows)

    def saga_changes_since(self, sequence: int) -> Sequence[SagaChange[E]]:
        """ADR-0067: the appends recorded with a saga id, with their events."""
        rows = self._connection.execute(
            "SELECT a.sequence, a.aggregate_id, a.from_version, a.event_count, s.saga_id FROM domainc_saga_appends s "
            "JOIN domainc_appends a ON a.sequence = s.sequence WHERE s.sequence > ? ORDER BY s.sequence",
            (sequence,),
        ).fetchall()
        return tuple(SagaChange(row[0], row[1], row[4], row[2], self._events(row[1], row[2], row[2] + row[3])) for row in rows)
