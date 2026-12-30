import json
from typing import Any, Callable, Generic, TypeVar

from ...application.ports.saga_store import DuplicateInput, Recorded, RecordResult, SagaInput, SagaStream, VersionConflict
from .sqlite import Connection, transaction

I = TypeVar("I")


class SqliteSagaStore(Generic[I]):
    """The inputs of every saga instance in the table `domainc_saga_inputs`
    (ADR-0067), in the same database file as the participants' tables or another."""

    def __init__(self, connection: Connection, encode: Callable[[I], Any], decode: Callable[[Any], I]) -> None:
        self._connection = connection
        self._encode = encode
        self._decode = decode

    def load(self, saga_id: str) -> SagaStream[I]:
        rows = self._connection.execute("SELECT input_id, data FROM domainc_saga_inputs WHERE saga_id = ? ORDER BY position", (saga_id,)).fetchall()
        inputs = tuple(SagaInput(row[0], self._decode(json.loads(row[1]))) for row in rows)
        return SagaStream(inputs, len(inputs))

    def record(self, saga_id: str, expected_version: int, input_id: str, input: I) -> RecordResult:
        """One transaction: the input id is looked up, the version is compared, the
        input is written."""

        def body() -> RecordResult:
            found = self._connection.execute("SELECT 1 FROM domainc_saga_inputs WHERE saga_id = ? AND input_id = ?", (saga_id, input_id)).fetchone()
            if found is not None:
                return DuplicateInput()
            actual = self._connection.execute("SELECT COUNT(*) FROM domainc_saga_inputs WHERE saga_id = ?", (saga_id,)).fetchone()[0]
            if actual != expected_version:
                return VersionConflict(actual)
            self._connection.execute(
                "INSERT INTO domainc_saga_inputs (saga_id, position, input_id, data) VALUES (?, ?, ?, ?)",
                (saga_id, actual + 1, input_id, json.dumps(self._encode(input))),
            )
            return Recorded(actual + 1)

        return transaction(self._connection, body)
