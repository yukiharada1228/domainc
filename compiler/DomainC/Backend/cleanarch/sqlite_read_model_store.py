import json
from typing import Any, Callable, Generic, TypeVar

from ...application.ports.read_model_store import ReadModelSnapshot, StoredReadModel
from .sqlite import Connection, transaction

M = TypeVar("M")


class SqliteReadModelStore(Generic[M]):
    """The read model `name` (one row per aggregate, and one for its
    generation once it was discarded). `encode` turns a model into something
    `json.dumps` accepts, `decode` back."""

    def __init__(self, connection: Connection, name: str, encode: Callable[[M], Any], decode: Callable[[Any], M]) -> None:
        self._connection = connection
        self._name = name
        self._encode = encode
        self._decode = decode

    def load(self, aggregate_id: str) -> StoredReadModel[M]:
        """One statement: the generation and the snapshot are of the same moment."""
        key = (self._name, aggregate_id)
        row = self._connection.execute(
            "SELECT (SELECT generation FROM domainc_read_model_generations WHERE name = ? AND aggregate_id = ?), "
            "(SELECT position FROM domainc_read_models WHERE name = ? AND aggregate_id = ?), "
            "(SELECT data FROM domainc_read_models WHERE name = ? AND aggregate_id = ?)",
            key + key + key,
        ).fetchone()
        generation = 0 if row[0] is None else row[0]
        if row[1] is None:
            return StoredReadModel(generation, None)
        return StoredReadModel(generation, ReadModelSnapshot(self._decode(json.loads(row[2])), row[1]))

    def save(self, aggregate_id: str, expected_generation: int, expected_position: int, snapshot: ReadModelSnapshot[M]) -> bool:
        """One transaction: the stored generation and position are compared, the model and its position are written in one row."""

        def body() -> bool:
            generation = self._connection.execute(
                "SELECT generation FROM domainc_read_model_generations WHERE name = ? AND aggregate_id = ?",
                (self._name, aggregate_id),
            ).fetchone()
            if (0 if generation is None else generation[0]) != expected_generation:
                return False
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
        """One transaction: deletes the row without reading it (it may not be
        readable) and starts the next generation."""

        def body() -> None:
            self._connection.execute("DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ?", (self._name, aggregate_id))
            self._connection.execute(
                "INSERT INTO domainc_read_model_generations (name, aggregate_id, generation) VALUES (?, ?, 1) "
                "ON CONFLICT (name, aggregate_id) DO UPDATE SET generation = generation + 1",
                (self._name, aggregate_id),
            )

        transaction(self._connection, body)
