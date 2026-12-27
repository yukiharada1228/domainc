import json
from typing import Any, Callable, Generic, Optional, TypeVar

from ...application.ports.read_model_store import ReadModelSnapshot
from .sqlite import Connection, transaction

M = TypeVar("M")


class SqliteReadModelStore(Generic[M]):
    """The read model `name` (one row per aggregate). `encode` turns a model
    into something `json.dumps` accepts, `decode` back."""

    def __init__(self, connection: Connection, name: str, encode: Callable[[M], Any], decode: Callable[[Any], M]) -> None:
        self._connection = connection
        self._name = name
        self._encode = encode
        self._decode = decode

    def load(self, aggregate_id: str) -> Optional[ReadModelSnapshot[M]]:
        row = self._connection.execute(
            "SELECT position, data FROM domainc_read_models WHERE name = ? AND aggregate_id = ?", (self._name, aggregate_id)
        ).fetchone()
        return None if row is None else ReadModelSnapshot(self._decode(json.loads(row[1])), row[0])

    def save(self, aggregate_id: str, expected_position: int, snapshot: ReadModelSnapshot[M]) -> bool:
        """One transaction: the stored position is compared, the model and its position are written in one row."""

        def body() -> bool:
            row = self._connection.execute(
                "SELECT position FROM domainc_read_models WHERE name = ? AND aggregate_id = ?", (self._name, aggregate_id)
            ).fetchone()
            if (0 if row is None else row[0]) != expected_position:
                return False
            self._connection.execute(
                "INSERT INTO domainc_read_models (name, aggregate_id, position, data) VALUES (?, ?, ?, ?) "
                "ON CONFLICT (name, aggregate_id) DO UPDATE SET position = excluded.position, data = excluded.data",
                (self._name, aggregate_id, snapshot.position, json.dumps(self._encode(snapshot.model))),
            )
            return True

        return transaction(self._connection, body)

    def discard(self, aggregate_id: str) -> None:
        """Deletes the row without reading it (it may not be readable)."""
        self._connection.execute("DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ?", (self._name, aggregate_id))
