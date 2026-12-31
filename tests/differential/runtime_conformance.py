"""Runs the conformance kit of a clean-architecture output
(conformance/adapter_conformance.py, ADR-0056) on the traces of the runtime
model (ADR-0050): on the layout's own in-memory stores, or on a subject of a
module of adapters (the mutants of adapter_mutants.py, the SQLite adapters).
What the kit replays and checks is described in the kit.

usage: runtime_conformance.py <parent dir of the package> <package name> <stem>.runtime.fixtures.json [<module of subjects> <subject> [fingerprints|legacy]]
  fingerprints: only the check of the event schema fingerprints (ADR-0062)
  legacy: only the check of the schema of events stored without one (ADR-0065)
"""
import importlib
import importlib.util
import json
import sys


def main() -> int:
    parent, package, fixtures_path = sys.argv[1], sys.argv[2], sys.argv[3]
    sys.path.insert(0, parent)
    mod = lambda name: importlib.import_module(package + "." + name)  # noqa: E731
    kit = mod("conformance.adapter_conformance")
    with open(fixtures_path, encoding="utf-8") as f:
        fx = json.load(f)
    subject = kit.in_memory
    if len(sys.argv) > 4:
        sys.dont_write_bytecode = True  # nothing is written beside the module of subjects
        spec = importlib.util.spec_from_file_location("subjects_under_test", sys.argv[4])
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        subject = module.subjects(kit, mod)[sys.argv[5]]
    if len(sys.argv) > 6 and sys.argv[6] in ("fingerprints", "legacy"):
        c = kit.check_event_schema_fingerprints(subject) if sys.argv[6] == "fingerprints" else kit.check_legacy_event_schema(subject)
        if c.status == "failed":
            print(c.detail, file=sys.stderr)
        print(json.dumps({"ok": c.status == "passed", "checks": {c.id: c.status}}, sort_keys=True, separators=(",", ":")))
        return 0
    report = kit.check_adapters(fx, subject)
    for m in report.messages:
        print(m, file=sys.stderr)
    by_id = {c.id: c for c in report.checks}
    needs = by_id.get("layers.commandIdNeedsSupport")
    dispatcher = by_id.get("layers.dispatcher")
    out = {
        "ok": report.ok,
        "traces": report.traces,
        "steps": report.steps,
        "failures": report.failures,
        "outcomes": report.outcomes,
        "checks": {c.id: c.status for c in report.checks},
        # the two checks of the generated layers, as before the kit
        "withoutCommandIds": "refused with an id, works without" if needs is not None and needs.status == "passed" else "WRONG",
        "dispatcherCheck": "not checked" if dispatcher is None else ("ok" if dispatcher.status == "passed" else dispatcher.detail),
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
