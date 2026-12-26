"""Runs the testgen fixtures (or the coverage cases) against a generated
Python module: every case through ENTRIES (wire functions) and, where a
façade exists, through API (named types). Expected values come from the
Lean reference semantics.

usage: py_harness.py <dir of the module> <module name> <fixtures.json>
"""
import importlib
import json
import sys


def main() -> int:
    mod_dir, mod_name, fixtures = sys.argv[1], sys.argv[2], sys.argv[3]
    sys.path.insert(0, mod_dir)
    m = importlib.import_module(mod_name)
    with open(fixtures, encoding="utf-8") as f:
        fx = json.load(f)
    # coverage cases are a top-level array
    cases = fx if isinstance(fx, list) else fx["cases"]
    fails = rejected = api = 0
    for c in cases:
        fn, arg, want = c["fn"], c["arg"], c["expected"]
        if isinstance(want, dict) and want.get("rejected") is True:
            try:
                m.ENTRIES[fn](arg)
                fails += 1
                print("accepted malformed", fn, json.dumps(arg), file=sys.stderr)
            except ValueError:
                rejected += 1
            continue
        if isinstance(want, dict) and len(want) == 1 and "result" in want:
            want = want["result"]
        try:
            got = m.ENTRIES[fn](arg)
        except Exception as ex:  # noqa: BLE001 - every failure is a mismatch
            fails += 1
            print("error", fn, repr(ex), file=sys.stderr)
            continue
        if got != want:
            fails += 1
            print("mismatch", fn, json.dumps(arg), json.dumps(got), json.dumps(want), file=sys.stderr)
        # the same case through the façade (named types)
        if fn in m.API:
            api += 1
            try:
                ga = m.API[fn](arg)
            except Exception as ex:  # noqa: BLE001
                ga = repr(ex)
            if ga != want:
                fails += 1
                print("facade mismatch", fn, json.dumps(arg), json.dumps(ga), file=sys.stderr)
    print(json.dumps({"total": len(cases), "failures": fails, "rejected": rejected, "api": api}, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
