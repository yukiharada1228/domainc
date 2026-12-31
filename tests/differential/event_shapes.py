# ADR-0062: the same as event_shapes.mjs on the Python layout (the same steps,
# the same output).
#
# usage: event_shapes.py <workspace> <package> <db> write|legacy|forget|recorded|open|read
import importlib
import json
import sys
from typing import Any, Callable

ws, pkg, path, phase = sys.argv[1:5]
sys.path.insert(0, ws)
main = importlib.import_module(pkg + ".main")
schema = importlib.import_module(pkg + ".adapters.schema")
pj = importlib.import_module(pkg + ".adapters.plain_json")
domain = importlib.import_module(pkg + ".domain.acct")
rm = importlib.import_module(pkg + ".application.read_models")
sq = importlib.import_module(pkg + ".adapters.gateways.sqlite")
conn = sq.connect(path)


def out(v: Any) -> None:
    print(json.dumps(v, separators=(",", ":")), flush=True)


def attempt(f: Callable[[], Any]) -> Any:
    try:
        return f()
    except Exception as e:  # noqa: BLE001 - every failure is reported the same way
        print(type(e).__name__ + ": " + str(e), file=sys.stderr)
        return {"thrown": True}


ids = ["a1", "a2", "a3"]
if phase == "legacy":
    rows = conn.execute("SELECT aggregate_id, version, data FROM domainc_events ORDER BY aggregate_id, version").fetchall()
    for aggregate_id, version, data in rows:
        stored = json.loads(data)
        if type(stored) is not dict or stored.get("v") != 2:
            raise ValueError("not a version 2 event: " + data)
        old = json.dumps(domain.encode_event(pj.from_plain(schema.EVENT, stored["event"])))
        conn.execute("UPDATE domainc_events SET data = ? WHERE aggregate_id = ? AND version = ?", (old, aggregate_id, version))
    conn.commit()
    out({"legacy": len(rows)})
elif phase == "forget":
    conn.execute("DROP TABLE IF EXISTS domainc_event_schemas")
    conn.execute("DROP TABLE IF EXISTS domainc_legacy_event_schema")
    out({"forget": True})
elif phase == "recorded":
    row = conn.execute("SELECT schema FROM domainc_legacy_event_schema WHERE id = 1").fetchone()
    out({"recorded": None if row is None else row[0]})
else:
    try:
        stores = main.sqlite_stores(conn)
    except Exception as e:  # noqa: BLE001 - the same as in event_shapes.mjs
        print(type(e).__name__ + ": " + str(e), file=sys.stderr)
        out({"step": "open", "r": {"thrown": True}})
        conn.close()
        sys.exit(0)
    if phase == "open":
        out({"step": "open", "r": {"thrown": False}})
        conn.close()
        sys.exit(0)
    c = main.create_controller(stores.events, stores.read_models)
    n = [0]

    def cmd(i: str, op: str, a: int) -> Any:
        n[0] += 1
        return c.dispatch("execute", {"aggregateId": i, "commandId": f"{phase}-{n[0] - 1}", "command": {"op": op, "amount": a}})

    if phase == "write":
        for i, op, a in [("a1", "deposit", 10), ("a1", "withdraw", 3), ("a1", "deposit", 5), ("a2", "deposit", 7), ("a2", "close", 0), ("a3", "deposit", 4)]:
            r = attempt(lambda: cmd(i, op, a))
            out({"step": "command", "id": i, "status": r.get("status", "thrown")})
    else:
        for i in ids:
            out({"step": "events", "id": i, "r": attempt(lambda: [pj.to_plain(schema.EVENT, e) for e in stores.events.load(i).events])})

        def check() -> Any:
            # ADR-0065: the schema of the events stored without one (layers declaring event schemas)
            legacy = getattr(stores, "legacy_event_schema", None)
            c = main.check_stored_events(stores.events) if legacy is None else main.check_stored_events(stores.events, legacy)
            for u in c.unreadable:
                print(u.aggregate_id + ": " + u.reason, file=sys.stderr)
            got = getattr(c, "legacy_event_schema", None)
            return {
                "aggregates": c.aggregates,
                "unreadable": [u.aggregate_id for u in c.unreadable],
                "legacy": None if got is None else {"schema": got.schema, "decided": got.decided},
            }

        out({"step": "check", "r": attempt(check)})

        class LoadOnly:
            def load(self, aggregate_id: str) -> Any:
                return stores.events.load(aggregate_id)

            def append(self, *args: Any) -> Any:
                raise RuntimeError("not used")

        without_changes = attempt(lambda: main.check_stored_events(LoadOnly()))
        out({"step": "checkWithoutChanges", "r": without_changes if isinstance(without_changes, dict) and without_changes.get("thrown") else {"thrown": False}})
        for i in ids:
            r = attempt(lambda: cmd(i, "deposit", 1))
            out({"step": "deposit", "id": i, "r": r if r.get("thrown") else {"status": r["status"]}})
        for i in ids:
            stored = stores.read_models.acct.load(i)
            snap = stored.snapshot
            if snap is not None and not stores.read_models.acct.save(i, stored.generation, snap.position, rm.ReadModelSnapshot(snap.model, snap.position + 100)):
                raise RuntimeError("could not damage the read model of " + i)
        for i in ids:
            r = attempt(lambda: c.dispatch("balanceOf", {"aggregateId": i}))
            out({"step": "held", "id": i, "r": r if r.get("thrown") else {"status": r["status"], "position": r["position"], "result": r["result"]}})
        rb = attempt(lambda: rm.Projector(stores.events, stores.read_models).rebuild_all())
        out({"step": "rebuild", "r": rb if isinstance(rb, dict) else {"aggregates": rb[0], "current": rb[1]}})
        for i in ids:
            r = attempt(lambda: c.dispatch("balanceOf", {"aggregateId": i}))
            out({"step": "query", "id": i, "r": r if r.get("thrown") else {"status": r["status"], "position": r["position"], "result": r["result"]}})
conn.close()
