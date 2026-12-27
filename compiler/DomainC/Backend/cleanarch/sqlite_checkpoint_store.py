from .sqlite import Connection


class SqliteCheckpointStore:
    def __init__(self, connection: Connection) -> None:
        self._connection = connection

    def load(self, name: str) -> int:
        row = self._connection.execute("SELECT sequence FROM domainc_checkpoints WHERE name = ?", (name,)).fetchone()
        return 0 if row is None else int(row[0])

    def save(self, name: str, sequence: int) -> None:
        self._connection.execute(
            "INSERT INTO domainc_checkpoints (name, sequence) VALUES (?, ?) ON CONFLICT (name) DO UPDATE SET sequence = excluded.sequence",
            (name, sequence),
        )
