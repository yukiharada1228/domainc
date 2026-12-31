"""Replays the traces of the model of driving a saga (ADR-0067 stages 3d to 5)
against the generated Python layers that drive it: the twin of
saga_conformance.mjs (same fixtures, same output).

usage: saga_conformance.py <parent dir of the package> <package name> <fixtures.json> [sqlite]
"""
import importlib
import json
import os
import sys
import tempfile

FEEDS = ("parts", "timer")


class Mismatch(Exception):
    pass


class Change:
    """An append recorded with a saga id, as `saga_changes_since` returns it."""

    def __init__(self, sequence, aggregate_id, saga_id, version, events):
        self.sequence = sequence
        self.aggregate_id = aggregate_id
        self.saga_id = saga_id
        self.version = version
        self.events = tuple(events)


def show(v):
    return json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def main() -> int:
    parent, package, fixtures_path = sys.argv[1], sys.argv[2], sys.argv[3]
    mode = sys.argv[4] if len(sys.argv) > 4 else "memory"
    sys.path.insert(0, parent)
    app = importlib.import_module(package + ".main")
    plain = importlib.import_module(package + ".adapters.plain_json")
    schema = importlib.import_module(package + ".adapters.schema")
    memory = importlib.import_module(package + ".adapters.gateways.in_memory_saga_store")
    memory_checkpoints = importlib.import_module(package + ".adapters.gateways.in_memory_checkpoint_store")
    sqlite = importlib.import_module(package + ".adapters.gateways.sqlite") if mode == "sqlite" else None
    with open(fixtures_path, encoding="utf-8") as f:
        fixtures = json.load(f)
    failed = 0
    steps = 0
    for t, trace in enumerate(fixtures["traces"]):
        # one store and one set of checkpoints per process (the same ones in memory)
        stores = []
        connections = []
        if sqlite is not None:
            path = os.path.join(tempfile.mkdtemp(prefix="saga-conf-"), "saga.db")
            for _ in range(fixtures["processes"]):
                connection = sqlite.connect(path)
                connections.append(connection)
                stores.append(app.sqlite_saga_stores(connection))
        else:

            class Kept:
                store = memory.InMemorySagaStore()
                checkpoints = memory_checkpoints.InMemoryCheckpointStore()

            stores = [Kept for _ in range(fixtures["processes"])]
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
                    runners[want["race"]].deliver("timer", sources["timer"], translate)
                if want.get("crash") is True:
                    raise RuntimeError("crashed after the participant recorded the command")
                return want["answer"]

        gateway = Gateway()
        for p in range(fixtures["processes"]):
            runners.append(app.create_saga_runner(gateway, stores[p].store, stores[p].checkpoints))
        # the feeds
        feeds = {f: [] for f in FEEDS}
        ctl = {"crash_at": None, "interrupt": None}

        class Source:
            def __init__(self, name):
                self.name = name

            def saga_changes_since(self, sequence):
                read = [c for c in feeds[self.name] if c.sequence > sequence]
                if ctl["interrupt"] is not None:
                    q = ctl["interrupt"]
                    ctl["interrupt"] = None
                    runners[q].deliver(self.name, self, translate)
                return read

        sources = {f: Source(f) for f in FEEDS}

        def translate(event, change):
            if ctl["crash_at"] is not None and change.sequence == ctl["crash_at"]:
                raise RuntimeError("crashed while delivering")
            if event is None:
                return None
            try:
                return plain.from_plain(schema.INPUT, event)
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
                    feeds[step["feed"]].append(Change(step["sequence"], step["aggregateId"], step["sagaId"], step["version"], step["events"]))
                elif step["op"] == "deliver":
                    if step.get("lose") is True:
                        stores[step["proc"]].checkpoints.save("saga-feed:" + step["feed"], 0)
                    ctl["crash_at"] = step.get("crashAt")
                    ctl["interrupt"] = step.get("interrupt")
                    try:
                        r = runner.deliver(step["feed"], sources[step["feed"]], translate)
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
