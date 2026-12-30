"""One database file used by the TypeScript layout and by the Python layout
(ADR-0057: the tables and the stored values are the same for both). This runs
a part of a scenario on the generated SQLite gateways over a given file,
through the controller, and prints every view model as canonical JSON;
sqlite_cross.mjs does the same on the TypeScript layout. A test runs one part
with one language and the next part with the other, on the same file, and
compares the output with a run in one language only.

usage: sqlite_cross.py <parent> <package> <fixtures> <scenario.json> <db> <from> <to> <resend 0|1> <finish 0|1>
  steps [from, to) of the scenario are executed; commands carry the id c<index>
  resend: before that, every command before `from` is sent again with its id
  finish: afterwards the queries are asked, every read model is rebuilt, the
          stores and the rows of the tables are printed, the queries are asked again
"""
import dataclasses
import importlib
import json
import sqlite3
import sys

parent, package, fixtures_path, scenario_path, path = sys.argv[1:6]
start, end, resend, finish = int(sys.argv[6]), int(sys.argv[7]), sys.argv[8] == "1", sys.argv[9] == "1"
sys.dont_write_bytecode = True
sys.path.insert(0, parent)


def mod(name):
    return importlib.import_module(package + "." + name)


app = mod("main")
schema = mod("adapters.schema")
to_plain = mod("adapters.plain_json").to_plain
with open(fixtures_path, encoding="utf-8") as f:
    fx = json.load(f)
with open(scenario_path, encoding="utf-8") as f:
    # steps that are not requests (ADR-0067: {"sagaChanges": true}) are left out
    steps = [step for step in json.load(f) if "useCase" in step]
names = fx["readModels"]
attributes = [f.name for f in dataclasses.fields(mod("application.read_models").ReadModelStores)] if names else []
commands = {s["useCase"] for t in fx["traces"] for s in t["steps"] if s["op"] == "command"}


def show(v):
    print(json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False), flush=True)


connection = sqlite3.connect(path, timeout=30.0, isolation_level=None)
stores = app.sqlite_stores(connection)
controller = app.create_controller(stores.events, stores.read_models) if names else app.create_controller(stores.events)


def send(i):
    step = steps[i]
    request = step["request"]
    # (a request that is not an object is passed as it is: the controller refuses it)
    if step["useCase"] in commands and isinstance(request, dict):
        request = dict(request)
        request[fx["commandIdField"]] = "c%d" % i
    return controller.dispatch(step["useCase"], request)


def queries(when):
    for i, step in enumerate(steps):
        if step["useCase"] not in commands:
            show({"query": i, "when": when, "answer": send(i)})


if resend:
    for i in range(start):
        if steps[i]["useCase"] in commands:
            show({"resent": i, "answer": send(i)})
for i in range(start, end):
    show({"step": i, "answer": send(i)})
if finish:
    queries("before the rebuild")
    if names:
        aggregates, current = mod("application.read_models").Projector(stores.events, stores.read_models).rebuild_all()
        show({"rebuildAll": {"aggregates": aggregates, "current": current}})
    for ident in dict.fromkeys(c.aggregate_id for c in stores.events.changes_since(0)):
        stream = stores.events.load(ident)
        read_models = {}
        for name, attribute in zip(names, attributes):
            s = getattr(stores.read_models, attribute).load(ident)
            read_models[name] = {
                "generation": s.generation,
                "position": 0 if s.snapshot is None else s.snapshot.position,
                "model": None if s.snapshot is None else to_plain(schema.READ_MODELS[name], s.snapshot.model),
            }
        show({"aggregate": ident, "version": stream.version, "events": [to_plain(schema.EVENT, e) for e in stream.events], "readModels": read_models})

    # the rows themselves, the stored values parsed (the text of a value may differ between the languages)
    def rows(sql):
        cursor = connection.execute(sql)
        columns = [d[0] for d in cursor.description]
        return [{c: (json.loads(v) if c == "data" else v) for c, v in zip(columns, row)} for row in cursor.fetchall()]

    show(
        {
            "rows": {
                "appends": rows("SELECT sequence, aggregate_id, from_version, event_count, command_id FROM domainc_appends ORDER BY sequence"),
                "events": rows("SELECT aggregate_id, version, data FROM domainc_events ORDER BY aggregate_id, version"),
                "readModels": rows("SELECT name, aggregate_id, position, data FROM domainc_read_models ORDER BY name, aggregate_id"),
                "generations": rows("SELECT name, aggregate_id, generation FROM domainc_read_model_generations ORDER BY name, aggregate_id"),
            }
        }
    )
    queries("after the rebuild")
connection.close()
