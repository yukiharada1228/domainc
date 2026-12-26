"""Runs a scenario against a clean-architecture output (ADR-0047): every step
goes through the controller, as a transport would call it. Prints the view
models as canonical JSON (sorted keys), one per line.

usage: cleanarch_runner.py <parent dir of the package> <package name> <scenario.json>
A step is { "useCase", "request" }; with "stale": true the use case reads
the stream as it was before its last event (another writer got in first).
"""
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

        def append(self, aggregate_id, expected_version, events):
            return self.inner.append(aggregate_id, expected_version, events)

    store = Store()
    controller = app.create_controller(store)
    with open(scenario_path, encoding="utf-8") as f:
        steps = json.load(f)
    for step in steps:
        store.stale = step.get("stale") is True
        vm = controller.dispatch(step["useCase"], step["request"])
        print(json.dumps(vm, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
