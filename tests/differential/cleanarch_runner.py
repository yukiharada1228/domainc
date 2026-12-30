"""Runs a scenario against a clean-architecture output (ADR-0047): every step
goes through the controller, as a transport would call it. Prints the view
models as canonical JSON (sorted keys), one per line.

usage: cleanarch_runner.py <parent dir of the package> <package name> <scenario.json>
A step is { "useCase", "request" }; with "stale": true the use case reads
the stream as it was before its last event (another writer got in first).
"failProjection" / "contendProjection": see below.
"""
import dataclasses
import importlib
import json
import sys


def main() -> int:
    parent, package, scenario_path = sys.argv[1], sys.argv[2], sys.argv[3]
    sys.path.insert(0, parent)
    app = importlib.import_module(package + ".main")
    gateways = importlib.import_module(package + ".adapters.gateways.in_memory_event_store")
    ports = importlib.import_module(package + ".application.ports.event_store")

    class Store:
        def __init__(self):
            self.inner = gateways.InMemoryEventStore()
            self.stale = False

        def load(self, aggregate_id):
            s = self.inner.load(aggregate_id)
            if not self.stale or len(s.events) == 0:
                return s
            return ports.EventStream(tuple(s.events)[:-1], s.version - 1)

        def append(self, aggregate_id, expected_version, events, command_id=None, saga_id=None):
            return self.inner.append(aggregate_id, expected_version, events, command_id, saga_id=saga_id)

        def find_command(self, aggregate_id, command_id):
            return self.inner.find_command(aggregate_id, command_id)

        # ADR-0067: recording refusals (commands a saga sends)
        def refuse(self, aggregate_id, expected_version, command_id):
            return self.inner.refuse(aggregate_id, expected_version, command_id)

        def is_refused(self, aggregate_id, command_id):
            return self.inner.is_refused(aggregate_id, command_id)

        # ADR-0067 stage 3c: saga ids recorded with appends
        def saga_changes_since(self, sequence):
            return self.inner.saga_changes_since(sequence)

    # ADR-0048: with "failProjection": true saving a read model raises during
    # this step; with "contendProjection": true the first save of the step is
    # refused as if another writer had got in first (the projector must retry).
    class Faulty:
        fail = False
        contend = False

        def __init__(self, inner):
            self.inner = inner

        def load(self, aggregate_id):
            return self.inner.load(aggregate_id)

        def save(self, aggregate_id, expected_generation, expected_position, snapshot):
            if Faulty.fail:
                raise RuntimeError("read model store is down")
            if Faulty.contend:
                Faulty.contend = False
                return False
            return self.inner.save(aggregate_id, expected_generation, expected_position, snapshot)

    store = Store()
    if hasattr(app, "in_memory_read_models"):
        models = app.in_memory_read_models()
        wrapped = type(models)(**{f.name: Faulty(getattr(models, f.name)) for f in dataclasses.fields(models)})
        controller = app.create_controller(store, wrapped)
    else:
        controller = app.create_controller(store)
    if hasattr(app, "in_memory_read_models"):
        # the in-memory read model store refuses a save from a stale position
        rms = importlib.import_module(package + ".adapters.gateways.in_memory_read_model_store")
        snap = importlib.import_module(package + ".application.ports.read_model_store").ReadModelSnapshot
        rm = rms.InMemoryReadModelStore()
        # (all in generation 0: nothing is discarded here; ADR-0059)
        first = rm.save("a", 0, 0, snap("m1", 2))
        stale = rm.save("a", 0, 0, snap("old", 1))
        nxt = rm.save("a", 0, 2, snap("m2", 3))
        check = {"check": "readModelStore", "first": first, "next": nxt, "stale": stale, "stored": rm.load("a").snapshot.model}
        print(json.dumps(check, sort_keys=True, separators=(",", ":")))
    with open(scenario_path, encoding="utf-8") as f:
        steps = json.load(f)
    for step in steps:
        # ADR-0067 stage 3c: {"sagaChanges": true} lists the appends recorded with a saga id
        if step.get("sagaChanges") is True:
            changes = [
                {"aggregateId": c.aggregate_id, "events": len(c.events), "sagaId": c.saga_id, "sequence": c.sequence, "version": c.version}
                for c in store.saga_changes_since(0)
            ]
            print(json.dumps({"sagaChanges": changes}, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
            continue
        store.stale = step.get("stale") is True
        Faulty.fail = step.get("failProjection") is True
        Faulty.contend = step.get("contendProjection") is True
        vm = controller.dispatch(step["useCase"], step["request"])
        print(json.dumps(vm, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
