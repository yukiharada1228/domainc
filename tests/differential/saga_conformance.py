"""Replays the traces of the model of driving a saga (ADR-0067 stages 3d to 6)
against the generated Python layers that drive it: the twin of
saga_conformance.mjs (same fixtures, same output).

usage: saga_conformance.py <parent dir of the packages> <package name> <participant package name> <fixtures.json> [sqlite]
The participant package is the --arch clean output of an aggregate entry: its
event stores are the feeds (stage 6, as in saga_conformance.mjs).
"""
import importlib
import json
import os
import sys
import tempfile

FEEDS = ("parts", "timer")


class Mismatch(Exception):
    pass


def show(v):
    return json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def main() -> int:
    parent, package, part, fixtures_path = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    mode = sys.argv[5] if len(sys.argv) > 5 else "memory"
    sys.path.insert(0, parent)
    app = importlib.import_module(package + ".main")
    plain = importlib.import_module(package + ".adapters.plain_json")
    schema = importlib.import_module(package + ".adapters.schema")
    memory = importlib.import_module(package + ".adapters.gateways.in_memory_saga_store")
    memory_checkpoints = importlib.import_module(package + ".adapters.gateways.in_memory_checkpoint_store")
    sqlite = importlib.import_module(package + ".adapters.gateways.sqlite") if mode == "sqlite" else None
    part_memory = importlib.import_module(part + ".adapters.gateways.in_memory_event_store")
    part_sqlite_store = importlib.import_module(part + ".adapters.gateways.sqlite_event_store")
    part_sqlite = importlib.import_module(part + ".adapters.gateways.sqlite")
    with open(fixtures_path, encoding="utf-8") as f:
        fixtures = json.load(f)
    failed = 0
    steps = 0
    for t, trace in enumerate(fixtures["traces"]):
        # one store and one set of checkpoints per process (the same ones in memory)
        # and, per process, each feed's event store (the same one in memory)
        stores = []
        events = []
        connections = []
        if sqlite is not None:
            tmp = tempfile.mkdtemp(prefix="saga-conf-")
            for _ in range(fixtures["processes"]):
                connection = sqlite.connect(os.path.join(tmp, "saga.db"))
                connections.append(connection)
                stores.append(app.sqlite_saga_stores(connection))
                mine = {}
                for f in FEEDS:
                    c = part_sqlite.connect(os.path.join(tmp, f + ".db"))
                    connections.append(c)
                    mine[f] = part_sqlite_store.SqliteEventStore(c, lambda e: e, lambda j: j)
                events.append(mine)
        else:

            class Kept:
                store = memory.InMemorySagaStore()
                checkpoints = memory_checkpoints.InMemoryCheckpointStore()

            stores = [Kept for _ in range(fixtures["processes"])]
            kept_events = {f: part_memory.InMemoryEventStore() for f in FEEDS}
            events = [kept_events for _ in range(fixtures["processes"])]
        queue = []
        runners = []

        class Gateway:
            def send(self, saga_id, command, command_id):
                if not queue:
                    raise Mismatch("sent %s %s; the model sends nothing more" % (command_id, show(plain.to_plain(schema.COMMAND, command))))
                want = queue.pop(0)
                got = {"commandId": command_id, "command": plain.to_plain(schema.COMMAND, command)}
                expected = {"commandId": want["commandId"], "command": want["command"]}
                if show(got) != show(expected):
                    raise Mismatch("sent %s; the model sends %s" % (show(got), show(expected)))
                if "interrupt" in want:
                    runners[want["interrupt"]].run_once(saga_id)
                if "race" in want:
                    runners[want["race"]].deliver("timer", Source(want["race"], "timer"), translate)
                if want.get("crash") is True:
                    raise RuntimeError("crashed after the participant recorded the command")
                return want["answer"]

        gateway = Gateway()
        for p in range(fixtures["processes"]):
            runners.append(app.create_saga_runner(gateway, stores[p].store, stores[p].checkpoints))
        # the feeds: the event stores, read by each process through its own one
        last_seq = {f: 0 for f in FEEDS}
        fillers = {f: 0 for f in FEEDS}
        ctl = {"crash_at": None, "interrupt": None}

        class Source:
            def __init__(self, proc, name):
                self.proc = proc
                self.name = name

            def saga_changes_since(self, sequence):
                read = events[self.proc][self.name].saga_changes_since(sequence)
                if ctl["interrupt"] is not None:
                    q = ctl["interrupt"]
                    ctl["interrupt"] = None
                    runners[q].deliver(self.name, Source(q, self.name), translate)
                return read

        # the harness's `translate`: a participant's event carrying a fact, the
        # timer's `fired` (the timeout of the fixtures), or nothing
        def to_input(event):
            if isinstance(event, dict) and "fact" in event:
                return event["fact"]
            if isinstance(event, dict) and "fired" in event:
                return fixtures["timerInput"]
            return None

        def translate(event, change):
            if ctl["crash_at"] is not None and change.sequence == ctl["crash_at"]:
                raise RuntimeError("crashed while delivering")
            value = to_input(event)
            if value is None:
                return None
            try:
                return plain.from_plain(schema.INPUT, value)
            except plain.PlainJsonError as e:
                raise Mismatch("the trace's event does not parse: %s" % e)

        problem = None
        for k, step in enumerate(trace["steps"]):
            steps += 1
            try:
                result = None
                runner = runners[step["proc"]]
                if step["op"] == "fact":
                    try:
                        value = plain.from_plain(schema.INPUT, step["input"])
                    except plain.PlainJsonError as e:
                        raise Mismatch("the trace's input does not parse: %s" % e)
                    result = runner.record_fact(trace["sagaId"], step["id"], value)
                elif step["op"] == "run":
                    queue[:] = list(step["sends"])
                    try:
                        r = runner.run_once(trace["sagaId"])
                        result = {"sent": r.sent, "recorded": r.recorded, "retry": r.retry}
                    except Mismatch:
                        raise
                    except RuntimeError as e:
                        result = {"error": str(e)}
                    if queue:
                        raise Mismatch("the model also sends %s" % show(queue))
                elif step["op"] == "emit":
                    es = events[step["proc"]][step["feed"]]
                    feed = step["feed"]
                    # the sequence numbers the trace skips: appends without a saga id
                    while last_seq[feed] + 1 < step["sequence"]:
                        r = es.append("filler", fillers[feed], [{"other": None}])
                        if type(r).__name__ != "Appended":
                            raise Mismatch("an append without a saga id was refused: %r" % (r,))
                        fillers[feed] += 1
                        last_seq[feed] += 1
                    r = es.append(step["aggregateId"], step["version"], list(step["stored"]), None, step["sagaId"])
                    if type(r).__name__ != "Appended":
                        raise Mismatch("the participant refused the append: %r" % (r,))
                    last_seq[feed] = step["sequence"]
                    listed = es.saga_changes_since(step["sequence"] - 1)
                    got = [{"sequence": c.sequence, "aggregateId": c.aggregate_id, "sagaId": c.saga_id, "version": c.version, "events": list(c.events)} for c in listed]
                    want_c = [{"sequence": step["sequence"], "aggregateId": step["aggregateId"], "sagaId": step["sagaId"], "version": step["version"], "events": step["stored"]}]
                    if show(got) != show(want_c):
                        raise Mismatch("saga_changes_since(%d) lists %s; the trace appended %s" % (step["sequence"] - 1, show(got), show(want_c)))
                    inputs = [to_input(e) for e in step["stored"]]
                    if show(inputs) != show(step["events"]):
                        raise Mismatch("translate gives %s; the trace's inputs are %s" % (show(inputs), show(step["events"])))
                elif step["op"] == "deliver":
                    if step.get("lose") is True:
                        stores[step["proc"]].checkpoints.save("saga-feed:" + step["feed"], 0)
                    ctl["crash_at"] = step.get("crashAt")
                    ctl["interrupt"] = step.get("interrupt")
                    try:
                        r = runner.deliver(step["feed"], Source(step["proc"], step["feed"]), translate)
                        result = {"changes": r.changes, "recorded": r.recorded, "checkpoint": r.checkpoint, "sagas": list(r.sagas)}
                    except Mismatch:
                        raise
                    except RuntimeError as e:
                        result = {"error": str(e)}
                    ctl["crash_at"] = None
                    ctl["interrupt"] = None
                if "result" in step and show(result) != show(step["result"]):
                    raise Mismatch("result %s; the model's is %s" % (show(result), show(step["result"])))
                stream = stores[0].store.load(trace["sagaId"])
                ids = [x.id for x in stream.inputs]
                if len(set(ids)) != len(ids):
                    raise Mismatch("an input is recorded twice: %s" % show(ids))
                v = runners[0].view(trace["sagaId"])
                got = {
                    "version": stream.version,
                    "log": [{"id": x.id, "input": plain.to_plain(schema.INPUT, x.input)} for x in stream.inputs],
                    "state": plain.to_plain(schema.STATE, v.state),
                    "terminal": v.terminal,
                    "completed": v.completed,
                    "pending": ["%d/%d" % (c.input, c.index) for c in v.pending],
                }
                if show(got) != show(step["expect"]):
                    raise Mismatch("the saga store holds %s; the model's holds %s" % (show(got), show(step["expect"])))
            except Mismatch as e:
                problem = "step %d (%s, process %d): %s" % (k, step["op"], step["proc"], e)
                break
            except Exception as e:  # noqa: BLE001 - any other failure is a difference too
                problem = "step %d (%s, process %d): threw: %s" % (k, step["op"], step["proc"], e)
                break
        for connection in connections:
            connection.close()
        if problem is not None:
            failed += 1
        out = {"trace": t, "ok": problem is None}
        if problem is not None:
            out["problem"] = problem
        print(json.dumps(out, separators=(",", ":"), ensure_ascii=False))
    print(json.dumps({"traces": len(fixtures["traces"]), "steps": steps, "failed": failed}, separators=(",", ":")))
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
