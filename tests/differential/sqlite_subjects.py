"""The generated SQLite gateways (ADR-0057) as subjects of the conformance
kit: every set of stores is a new database file; `reopen` is another
connection to the same file; the event schema fingerprints, and the schema of
events stored without one, are checked with the gateways' check_event_schemas
(ADR-0062, ADR-0065).

subjects(kit, mod) -> {"sqlite": subject}
"""
import os
import tempfile


def subjects(kit, mod):
    app = mod("main")
    sqlite = mod("adapters.gateways.sqlite")

    def open_stores(path):
        connection = sqlite.connect(path)
        stores = app.sqlite_stores(connection)
        return kit.StoreSet(
            events=stores.events,
            read_models=getattr(stores, "read_models", None),
            checkpoints=getattr(stores, "checkpoints", None),
            reopen=lambda: open_stores(path),
            close=connection.close,
            check_event_schemas=lambda fingerprints: sqlite.check_event_schemas(connection, fingerprints),
            # (the kit's storages hold no events stored without a schema: nothing to read)
            legacy_event_schema=lambda fingerprints, declared: sqlite.check_event_schemas(connection, fingerprints, lambda stored, n: False, declared),
        )

    return {"sqlite": lambda: open_stores(os.path.join(tempfile.mkdtemp(prefix="domainc-sqlite-"), "app.db"))}
