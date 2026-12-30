"""Runs a saga scenario against the generated layers that drive a saga
(ADR-0067 stage 3b): the Python twin of saga_runner.mjs (same scenario, same
output).

usage: saga_runner.py <parent dir of the package> <package name> <scenario.json> [sqlite]
"""
import importlib
import json
import os
import sys
import tempfile


def main() -> int:
    parent, package, scenario_path = sys.argv[1], sys.argv[2], sys.argv[3]
    mode = sys.argv[4] if len(sys.argv) > 4 else ""
    sys.path.insert(0, parent)
    app = importlib.import_module(package + ".main")
    plain = importlib.import_module(package + ".adapters.plain_json")
    schema = importlib.import_module(package + ".adapters.schema")

    class Participants:
        def __init__(self):
            self.recorded = {}
            self.queue = []
            self.crash = False
            self.sends = []

        def send(self, saga_id, command, command_id):
            self.sends.append({"commandId": command_id, "command": plain.to_plain(schema.COMMAND, command)})
            outcome = self.recorded.get(command_id)
            if outcome is None:
                outcome = self.queue.pop(0) if self.queue else "retry"
                if outcome != "retry":
                    self.recorded[command_id] = outcome
            if self.crash:
                self.crash = False
                raise RuntimeError("crashed after the participant recorded the command")
            return outcome

    participants = Participants()
    if mode == "sqlite":
        sqlite = importlib.import_module(package + ".adapters.gateways.sqlite")
        path = os.path.join(tempfile.mkdtemp(prefix="saga-"), "saga.db")
        connections = []

        def open_stores():
            if connections:
                connections.pop().close()
            connection = sqlite.connect(path)
            connections.append(connection)
            return app.sqlite_saga_stores(connection)

    else:
        # in memory: reopening keeps the same stores
        memory = importlib.import_module(package + ".adapters.gateways.in_memory_saga_store")
        memory_checkpoints = importlib.import_module(package + ".adapters.gateways.in_memory_checkpoint_store")

        class Kept:
            store = memory.InMemorySagaStore()
            checkpoints = memory_checkpoints.InMemoryCheckpointStore()

        def open_stores():
            return Kept

    stores = open_stores()
    runner = app.create_saga_runner(participants, stores.store, stores.checkpoints)
    feeds = {}

    class Feed:
        def __init__(self):
            self.changes = []

        def saga_changes_since(self, sequence):
            return [c for c in self.changes if c.sequence > sequence]

    class Change:
        def __init__(self, c):
            self.sequence = c["sequence"]
            self.aggregate_id = c["aggregateId"]
            self.saga_id = c["sagaId"]
            self.version = c["version"]
            self.events = c["events"]

    def translate(event, change):
        if type(event) is not dict or "input" not in event:
            return None
        try:
            return plain.from_plain(schema.INPUT, event["input"])
        except plain.PlainJsonError:
            raise ValueError("invalid input")

    with open(scenario_path, encoding="utf-8") as f:
        scenario = json.load(f)
    for step in scenario:
        participants.sends = []
        participants.queue = list(step.get("outcomes", []))
        participants.crash = step.get("crash") is True
        if step["op"] == "reopen":
            stores = open_stores()
            runner = app.create_saga_runner(participants, stores.store, stores.checkpoints)
            print(json.dumps({"step": "reopen"}, separators=(",", ":")))
            continue
        if step["op"] == "deliver":
            feed = feeds.setdefault(step["feed"], Feed())
            feed.changes.extend(Change(c) for c in step.get("changes", []))
            if step.get("fromStart") is True:
                stores.checkpoints.save("saga-feed:" + step["feed"], 0)
            try:
                r = runner.deliver(step["feed"], feed, translate)
                out = {"changes": r.changes, "recorded": r.recorded, "checkpoint": r.checkpoint, "sagas": list(r.sagas)}
            except ValueError as e:
                out = {"error": str(e)}
        elif step["op"] == "record":
            try:
                value = plain.from_plain(schema.INPUT, step["input"])
            except plain.PlainJsonError:
                out = {"error": "invalid input"}
            else:
                try:
                    out = {"result": runner.record_fact(step["saga"], step["id"], value)}
                except ValueError as e:
                    out = {"error": str(e)}
        else:
            try:
                r = runner.run_once(step["saga"])
                out = {"sent": r.sent, "recorded": r.recorded, "retry": r.retry}
            except RuntimeError as e:
                out = {"error": str(e)}
        v = runner.view(step["saga"])
        out["sends"] = participants.sends
        out["view"] = {
            "state": plain.to_plain(schema.STATE, v.state),
            "terminal": v.terminal,
            "completed": v.completed,
            "version": v.version,
            "issued": [{"at": "%d/%d" % (c.input, c.index), "command": plain.to_plain(schema.COMMAND, c.command)} for c in v.issued],
            "pending": ["%d/%d" % (c.input, c.index) for c in v.pending],
        }
        out["step"] = step["op"]
        out["saga"] = step["saga"]
        print(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
