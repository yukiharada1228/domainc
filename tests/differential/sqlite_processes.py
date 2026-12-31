"""The generated SQLite gateways (ADR-0057) under several processes and under
processes that stop in the middle of a write. What a single process cannot
show: the conformance kit's own checks run in one process.

  race  <parent> <package> <fixtures>   several processes send commands to one
                                        aggregate at the same time, through the
                                        generated controller, each on its own
                                        connection
  crash <parent> <package> <fixtures>   a process is killed (SIGKILL) before its
                                        k-th SQL statement, for every k; the
                                        database is inspected, then a new
                                        process carries on (crash-rebuild:
                                        only the k inside the rebuild that
                                        ends the run)

  rebuild <parent> <package> <fixtures> the rows of the read models are damaged
                                        with SQL (a wrong position; data that
                                        cannot be read), then rebuilt (ADR-0058)

  stale <parent> <package> <fixtures>   a process reads a damaged read model
                                        and stops before saving; another
                                        process rebuilds the read model and
                                        appends; the first carries on: its
                                        save is refused (ADR-0059)

  legacy <parent> <package> <fixtures>  a database file as the layers left it
                                        before generations (ADR-0059) is
                                        opened and used

All print one JSON line: {"ok": ..., "problems": [...], ...}.
(worker-race / worker-crash / worker-stale are the child processes.)
"""
import dataclasses
import importlib
import json
import os
import signal
import sqlite3
import subprocess
import sys
import tempfile
import time

mode, parent, package, fixtures_path = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
rest = sys.argv[5:]
sys.dont_write_bytecode = True
sys.path.insert(0, parent)


def mod(name):
    return importlib.import_module(package + "." + name)


app = mod("main")
schema = mod("adapters.schema")
to_plain = mod("adapters.plain_json").to_plain
with open(fixtures_path, encoding="utf-8") as f:
    fx = json.load(f)
names = fx["readModels"]
attributes = [f.name for f in dataclasses.fields(mod("application.read_models").ReadModelStores)] if names else []


def tmp():
    return os.path.join(tempfile.mkdtemp(prefix="domainc-sqlite-"), "app.db")


def raw(path):
    return sqlite3.connect(path, timeout=30.0, isolation_level=None)


def controller_of(stores, events=None):
    events = stores.events if events is None else events
    return app.create_controller(events, stores.read_models) if names else app.create_controller(events)


def commands():
    """The distinct commands of the traces, in order of first appearance."""
    seen, out = set(), []
    for t in fx["traces"]:
        for s in t["steps"]:
            if s["op"] != "command":
                continue
            key = json.dumps([s["useCase"], s["request"]], sort_keys=True)
            if key not in seen:
                seen.add(key)
                out.append((s["useCase"], s["request"]))
    return out


def plain_events(events):
    return [to_plain(schema.EVENT, e) for e in events]


def read_models_of(read_models, ident):
    out = {}
    for name, attribute in zip(names, attributes):
        s = getattr(read_models, attribute).load(ident).snapshot
        out[name] = {"position": 0} if s is None else {"position": s.position, "model": to_plain(schema.READ_MODELS[name], s.model)}
    return out


def projected(stores, ident):
    """What a projection of the stored stream is: a fresh in-memory read model caught up from it."""
    if not names:
        return {}
    fresh = app.in_memory_read_models()
    mod("application.read_models").Projector(stores.events, fresh).catch_up(ident)
    return read_models_of(fresh, ident)


def request(c, ident, command_id):
    r = dict(c[1])
    r[fx["idField"]] = ident
    r[fx["commandIdField"]] = command_id
    return r


# ---------------------------------------------------------------- race
WORKERS = 4
ROUNDS = 30


class Slow:
    """Between reading the stream and appending, other processes get their turn."""

    def __init__(self, inner):
        self._inner = inner

    def load(self, aggregate_id):
        s = self._inner.load(aggregate_id)
        time.sleep(0.002)
        return s

    def __getattr__(self, name):
        return getattr(self._inner, name)


def worker_race():
    path, worker, go = rest[0], int(rest[1]), rest[2]
    stores = app.sqlite_stores(raw(path))
    controller = controller_of(stores, Slow(stores.events))
    cmds = commands()
    while not os.path.exists(go):
        time.sleep(0.001)
    out = []
    last = {}
    for r in range(ROUNDS):
        c = cmds[(worker * 7 + r) % len(cmds)]
        vm = controller.dispatch(c[0], request(c, "race", "w%d-%d" % (worker, r)))
        out.append({"status": vm["status"], "version": vm.get("version"), "events": vm.get("events")})
        # read models never go back (also as seen from another process)
        for name, attribute in zip(names, attributes):
            s = getattr(stores.read_models, attribute).load("race").snapshot
            p = 0 if s is None else s.position
            if p < last.get(name, 0):
                out.append({"status": "READ MODEL WENT BACK", "name": name, "from": last[name], "to": p})
            last[name] = max(last.get(name, 0), p)
    # the same command, with the same id, from every process
    vm = controller.dispatch(rest[3], request((rest[3], json.loads(rest[4])), "same", "one-id"))
    out.append({"same": vm["status"], "events": vm.get("events")})
    print(json.dumps(out))


def race():
    path = tmp()
    app.sqlite_stores(raw(path))  # creates the tables before the workers start
    go = path + ".go"
    first = next(s for t in fx["traces"] for s in t["steps"] if s["op"] == "command" and s["outcome"] == "accepted")
    children = [
        subprocess.Popen(
            [sys.executable, "-I", __file__, "worker-race", parent, package, fixtures_path, path, str(w), go, first["useCase"], json.dumps(first["request"])],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        for w in range(WORKERS)
    ]
    time.sleep(0.3)
    open(go, "w").close()
    problems, everything = [], []
    for w, child in enumerate(children):
        stdout, stderr = child.communicate()
        if child.returncode != 0:
            problems.append("worker %d failed: %s" % (w, " | ".join(stderr.strip().splitlines()[-2:])))
        else:
            everything.extend(dict(x, worker=w) for x in json.loads(stdout.strip().splitlines()[-1]))
    stores = app.sqlite_stores(raw(path))

    def count(status):
        return len([x for x in everything if x.get("status") == status])

    # every stored event was appended by exactly one accepted command, decided at the version the stream then had
    stream = stores.events.load("race")
    stored = plain_events(stream.events)
    at = 0
    for a in sorted((x for x in everything if x.get("status") == "accepted"), key=lambda x: x["version"]):
        if a["version"] - len(a["events"]) != at:
            problems.append("an accepted command ends at version %d with %d events, but the one before ends at %d" % (a["version"], len(a["events"]), at))
        elif stored[at : a["version"]] != a["events"]:
            problems.append("the events stored at %d..%d are not the accepted command's" % (at, a["version"]))
        at = a["version"]
    if at != stream.version:
        problems.append("the accepted commands account for %d events, the stream has %d" % (at, stream.version))
    if stream.version != len(stream.events):
        problems.append("the version is not the number of events")
    for x in everything:
        if "status" in x and x["status"] not in ("accepted", "rejected", "conflict"):
            problems.append("a command returned " + json.dumps(x, sort_keys=True))
    changes = [c for c in stores.events.changes_since(0) if c.aggregate_id == "race"]
    if len(changes) != count("accepted"):
        problems.append("%d accepted commands, %d appends listed" % (count("accepted"), len(changes)))
    # (whether a race took place - conflicts, several winners - is for the caller to require: it depends on the domain)
    # one command id sent by every process: applied once
    same_id = [x for x in everything if "same" in x]
    applied = [x for x in same_id if x["same"] == "accepted"]
    once = stores.events.load("same")
    if len(applied) != 1:
        problems.append("the command sent by %d processes with one id was accepted %d times: %r" % (WORKERS, len(applied), [x["same"] for x in same_id]))
    elif plain_events(once.events) != applied[0]["events"]:
        problems.append("the stream of the command sent with one id is not that command's events")
    if any(x["same"] not in ("accepted", "duplicate", "rejected", "conflict") for x in same_id):
        problems.append("one id: %r" % [x["same"] for x in same_id])
    # the read models are projections of a prefix; caught up, of the whole stream
    if names:
        for ident in ("race", "same"):
            before = read_models_of(stores.read_models, ident)
            version = stores.events.load(ident).version
            for name in names:
                if before[name]["position"] > version:
                    problems.append("read model %s of %s is ahead of the stream" % (name, ident))
            mod("application.read_models").Projector(stores.events, stores.read_models).catch_up(ident)
            want = projected(stores, ident)
            got = read_models_of(stores.read_models, ident)
            if got != want:
                problems.append("read models of %s after catching up: %s, a projection of the stream is %s" % (ident, json.dumps(got, sort_keys=True), json.dumps(want, sort_keys=True)))
    print(
        json.dumps(
            {
                "ok": not problems,
                "problems": problems[:10],
                "workers": WORKERS,
                "commands": len(everything) - len(same_id),
                "accepted": count("accepted"),
                "rejected": count("rejected"),
                "conflict": count("conflict"),
                "version": stream.version,
                "oneId": sorted(x["same"] for x in same_id),
            },
            sort_keys=True,
        )
    )


# ---------------------------------------------------------------- crash
SCRIPT_MAX = 14
IDENT = "crash"


def script_of():
    """The commands of the crash test: the distinct commands, in turn."""
    cmds = commands()
    return [cmds[i % len(cmds)] for i in range(SCRIPT_MAX)]


class Killing:
    """A connection that kills the process before its `kill_at`-th statement (0: never)."""

    def __init__(self, connection, kill_at):
        self._connection, self._kill_at, self.n = connection, kill_at, 0

    def execute(self, sql, parameters=()):
        self.n += 1
        if self.n == self._kill_at:
            sys.stdout.flush()
            os.kill(os.getpid(), signal.SIGKILL)
            time.sleep(60)  # the signal ends the process; nothing more is executed
        return self._connection.execute(sql, parameters)


def worker_crash():
    path, kill_at, start = rest[0], int(rest[1]), int(rest[2])
    connection = Killing(raw(path), kill_at)
    stores = app.sqlite_stores(connection)
    controller = controller_of(stores)
    script = script_of()
    for i in range(start, len(script)):
        vm = controller.dispatch(script[i][0], request(script[i], IDENT, "c%d" % i))
        # a line per finished command: what the client of this process knows
        print(json.dumps({"done": i, "status": vm["status"]}), flush=True)
    # ... and, after the commands, a rebuild (ADR-0059: a discard is two writes)
    print(json.dumps({"rebuildAt": connection.n}), flush=True)
    if names:
        mod("application.read_models").Projector(stores.events, stores.read_models).rebuild(IDENT)
    print(json.dumps({"statements": connection.n}), flush=True)


def crash():
    problems = []

    def run(path, kill_at, start):
        r = subprocess.run(
            [sys.executable, "-I", __file__, "worker-crash", parent, package, fixtures_path, path, str(kill_at), str(start)], capture_output=True, text=True
        )
        lines = [json.loads(line) for line in r.stdout.strip().splitlines()]
        statements = next((x["statements"] for x in lines if "statements" in x), None)
        rebuild_at = next((x["rebuildAt"] for x in lines if "rebuildAt" in x), None)
        return {
            "killed": r.returncode == -signal.SIGKILL,
            "code": r.returncode,
            "done": [x for x in lines if "done" in x],
            "statements": statements,
            "rebuildAt": rebuild_at,
            "stderr": r.stderr,
        }

    def state(path):
        connection = raw(path)
        stores = app.sqlite_stores(connection)
        stream = stores.events.load(IDENT)
        out = {
            "version": stream.version,
            "events": plain_events(stream.events),
            "readModels": read_models_of(stores.read_models, IDENT) if names else {},
            "projected": projected(stores, IDENT),
            "generations": {name: getattr(stores.read_models, attribute).load(IDENT).generation for name, attribute in zip(names, attributes)},
        }
        # the rows themselves: every append has all its events, and nothing else is stored
        appends = connection.execute("SELECT from_version, event_count, command_id FROM domainc_appends WHERE aggregate_id = ? ORDER BY sequence", (IDENT,)).fetchall()
        at, tiled = 0, True
        for a in appends:
            tiled = tiled and a[0] == at
            at += a[1]
        tiled = tiled and at == connection.execute("SELECT COUNT(*) FROM domainc_events WHERE aggregate_id = ?", (IDENT,)).fetchone()[0]
        out["tiled"] = tiled
        out["commandIds"] = [a[2] for a in appends]
        connection.close()
        return out

    # the run nobody interrupts: what every interrupted run must end as
    ref_path = tmp()
    ref = run(ref_path, 0, 0)
    if ref["code"] != 0 or ref["statements"] is None:
        print(json.dumps({"ok": False, "problems": ["the uninterrupted run failed: " + ref["stderr"][-300:]]}))
        return
    want = state(ref_path)
    # the states the stores go through: after each command, the version and the read models
    boundaries = [{"version": 0}]
    stores = app.sqlite_stores(raw(tmp()))
    controller = controller_of(stores)
    script = script_of()
    for i, c in enumerate(script):
        controller.dispatch(c[0], request(c, IDENT, "c%d" % i))
        boundaries.append({"version": stores.events.load(IDENT).version, "readModels": read_models_of(stores.read_models, IDENT) if names else {}})
    accepted = len([d for d in ref["done"] if d["status"] == "accepted"])
    if accepted < 3:
        problems.append("the script accepts only %d commands" % accepted)
    killed_runs = mid_command = in_rebuild = 0
    for k in range(1 if mode == "crash" else ref["rebuildAt"] + 1, ref["statements"] + 1):
        path = tmp()
        first = run(path, k, 0)
        if not first["killed"]:
            problems.append("kill point %d: the process was not killed (code %r) %s" % (k, first["code"], first["stderr"][-200:]))
            continue
        killed_runs += 1
        nxt = len(first["done"])  # the command in flight when the process stopped
        mid = state(path)
        before = boundaries[nxt]
        after = boundaries[min(nxt + 1, len(boundaries) - 1)]
        where = "kill point %d (command %d in flight)" % (k, nxt)
        if mid["version"] not in (before["version"], after["version"]):
            problems.append("%s: the stream is at %d; the command in flight is either applied (%d) or not (%d)" % (where, mid["version"], after["version"], before["version"]))
        if mid["events"] != want["events"][: mid["version"]]:
            problems.append(where + ": the stored events are not a prefix of the uninterrupted run's")
        if not mid["tiled"]:
            problems.append(where + ": an append is stored without all of its events, or events without their append")
        if mid["version"] != before["version"]:
            mid_command += 1
        for name in names:
            got = mid["readModels"][name]
            # a read model is the projection of a prefix that some command ended at
            b = next((x for x in boundaries if "readModels" in x and x["readModels"][name]["position"] == got["position"]), None)
            if got["position"] > mid["version"]:
                problems.append("%s: read model %s is ahead of the stream" % (where, name))
            elif got["position"] != 0 and (b is None or b["readModels"][name] != got):
                problems.append("%s: read model %s at position %d is not the projection of that prefix" % (where, name, got["position"]))
            # stopped in the rebuild (every command was answered): a read model that is
            # no longer at the end of the stream was discarded, and is in a new generation
            generation = mid["generations"][name]
            if nxt == len(boundaries) - 1:
                if got["position"] != mid["version"]:
                    in_rebuild += 1
                    if generation == 0:
                        problems.append("%s: read model %s was removed without a new generation" % (where, name))
                if generation > 1:
                    problems.append("%s: read model %s is in generation %d after one discard" % (where, name, generation))
            elif generation != 0:
                problems.append("%s: read model %s is in generation %d before any discard" % (where, name, generation))
        # a new process carries on: it sends the command in flight again, with its id
        second = run(path, 0, nxt)
        if second["code"] != 0:
            problems.append("%s: the process started afterwards failed: %s" % (where, second["stderr"][-200:]))
            continue
        end = state(path)
        if end["events"] != want["events"]:
            problems.append(where + ": after carrying on, the stream differs from the uninterrupted run's")
        if end["readModels"] != want["readModels"] or end["readModels"] != end["projected"]:
            problems.append(where + ": after carrying on, the read models differ from the uninterrupted run's")
        if end["commandIds"] != want["commandIds"] or not end["tiled"]:
            problems.append(where + ": after carrying on, the recorded appends differ from the uninterrupted run's")
        for d in second["done"]:
            r = ref["done"][d["done"]]["status"]
            if not (d["status"] == r or (d["done"] == nxt and r == "accepted" and d["status"] == "duplicate")):
                problems.append("%s: command %d returned %s, the uninterrupted run %s" % (where, d["done"], d["status"], r))
    # (without read models a command executes nothing after its commit: there is no such point)
    if mode == "crash" and mid_command == 0 and names:
        problems.append("no kill point fell after a commit (the test did not stop a process between a commit and its reply)")
    if in_rebuild == 0 and names:
        problems.append("no kill point fell between the discard and the save of the rebuild")
    print(
        json.dumps(
            {"ok": not problems, "problems": problems[:10], "commands": len(ref["done"]), "accepted": accepted, "statements": ref["statements"], "killedRuns": killed_runs, "appliedButNotReplied": mid_command},
            sort_keys=True,
        )
    )


# ---------------------------------------------------------------- rebuild
def rebuild():
    problems = []
    if not names:
        print(json.dumps({"ok": True, "problems": [], "aggregates": 0}))
        return
    path = tmp()
    connection = raw(path)
    stores = app.sqlite_stores(connection)
    controller = controller_of(stores)
    projector = mod("application.read_models").Projector(stores.events, stores.read_models)
    script = script_of()
    for a in ("x", "y"):
        for i, c in enumerate(script):
            controller.dispatch(c[0], request(c, a, "c%d" % i))
    sound = {a: read_models_of(stores.read_models, a) for a in ("x", "y")}
    version = stores.events.load("x").version
    if version == 0 or sound["x"] != projected(stores, "x"):
        problems.append("before the damage the read models are not the projection of the stream")
    # damage, behind the back of the gateways: x claims a position it never reached, y cannot be read at all
    connection.execute("UPDATE domainc_read_models SET position = position + 5 WHERE aggregate_id = ?", ("x",))
    connection.execute("UPDATE domainc_read_models SET data = ? WHERE aggregate_id = ?", ("{ not json", "y"))
    if read_models_of(stores.read_models, "x") == sound["x"]:
        problems.append("the damage to x was not stored")
    # catching up trusts the position: it reports x as current and leaves it damaged
    if not projector.catch_up("x") or read_models_of(stores.read_models, "x") == sound["x"]:
        problems.append("catching up repaired x (it is expected not to)")
    try:
        read_models_of(stores.read_models, "y")
        problems.append("the damaged row of y could be read")
    except Exception:  # noqa: BLE001 - the row cannot be read
        pass
    # rebuild x: the projection again; y is untouched
    if not projector.rebuild("x") or read_models_of(stores.read_models, "x") != sound["x"]:
        problems.append("after rebuilding x its read models are not the projection of its stream")
    # rebuild everything: also the row that cannot be read (it is deleted without being read)
    everything = projector.rebuild_all()
    if tuple(everything) != (2, True):
        problems.append("rebuild_all returned %r" % (everything,))
    for a in ("x", "y"):
        got = read_models_of(stores.read_models, a)
        if got != sound[a] or got != projected(stores, a):
            problems.append("after rebuild_all the read models of %s are not the projection of its stream" % a)
    # the stream was never touched, and another connection sees the rebuilt read models
    if stores.events.load("x").version != version:
        problems.append("the stream changed")
    connection.close()
    again = app.sqlite_stores(raw(path))
    for a in ("x", "y"):
        if read_models_of(again.read_models, a) != sound[a]:
            problems.append("another connection does not see the rebuilt read models of %s" % a)
    print(json.dumps({"ok": not problems, "problems": problems[:10], "aggregates": everything[0], "version": version}, sort_keys=True))


# ---------------------------------------------------------------- stale (ADR-0059)
class Held:
    """A read model store as a call in flight sees it: what it read then, and the store's own save."""

    def __init__(self, held, store):
        self._held, self._store = held, store

    def load(self, aggregate_id):
        return self._held

    def save(self, aggregate_id, expected_generation, expected_position, snapshot):
        return self._store.save(aggregate_id, expected_generation, expected_position, snapshot)


def position_of(stored):
    return 0 if stored.snapshot is None else stored.snapshot.position


def worker_stale():
    path, ready, go = rest[0], rest[1], rest[2]
    stores = app.sqlite_stores(raw(path))
    # a call in flight: it has read the read models and has not saved yet
    held = {attribute: getattr(stores.read_models, attribute).load("x") for attribute in attributes}
    open(ready, "w").close()
    while not os.path.exists(go):
        time.sleep(0.001)
    # it carries on: it reads the events as they now are, and saves on top of what it read then
    proxy = type(stores.read_models)(**{attribute: Held(held[attribute], getattr(stores.read_models, attribute)) for attribute in attributes})
    current = mod("application.read_models").Projector(stores.events, proxy).catch_up("x")
    out = {name: {"generation": held[attribute].generation, "position": position_of(held[attribute])} for name, attribute in zip(names, attributes)}
    print(json.dumps({"current": current, "held": out}), flush=True)


def stale():
    problems = []
    if not names:
        print(json.dumps({"ok": True, "problems": [], "damaged": 0}))
        return
    script = script_of()
    # which command of the script is the last one accepted (it is kept for after the rebuild)
    dry = app.create_controller()
    last_ok = -1
    for i, c in enumerate(script):
        if dry.dispatch(c[0], request(c, "x", "c%d" % i))["status"] == "accepted":
            last_ok = i
    path = tmp()
    connection = raw(path)
    stores = app.sqlite_stores(connection)
    controller = controller_of(stores)
    projector = mod("application.read_models").Projector(stores.events, stores.read_models)

    def rows():
        return dict(connection.execute("SELECT name, data FROM domainc_read_models WHERE aggregate_id = ?", ("x",)).fetchall())

    early = None
    for i in range(max(last_ok, 0)):
        controller.dispatch(script[i][0], request(script[i], "x", "c%d" % i))
        if early is None and len(rows()) == len(names):
            early = rows()
    sound = read_models_of(stores.read_models, "x")
    version = stores.events.load("x").version
    if last_ok < 1 or version == 0 or early is None:
        problems.append("the script accepts too few commands for this test")
    # damage: an earlier model at the position of the end of the stream (the position a rebuild leaves)
    damaged = [name for name in names if early is not None and early[name] != rows()[name]]
    for name in damaged:
        connection.execute("UPDATE domainc_read_models SET data = ? WHERE aggregate_id = ? AND name = ?", (early[name], "x", name))
    if not damaged or read_models_of(stores.read_models, "x") == sound:
        problems.append("no read model could be damaged (every earlier model equals the last)")
    # another process reads the damaged read models, and waits
    ready, go = path + ".ready", path + ".go"
    child = subprocess.Popen(
        [sys.executable, "-I", __file__, "worker-stale", parent, package, fixtures_path, path, ready, go], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
    )
    waited = 0.0
    while not os.path.exists(ready) and waited < 60 and child.poll() is None:
        time.sleep(0.005)
        waited += 0.005
    if not os.path.exists(ready):
        problems.append("the other process did not start")
    # the rebuild: the projection again, at the position the damaged read models claimed
    if not projector.rebuild("x") or read_models_of(stores.read_models, "x") != sound:
        problems.append("after the rebuild the read models are not the projection of the stream")
    # an append the read models do not see yet (they are left to a dispatcher): the other process has events pending
    last = script[last_ok]
    vm = app.create_controller(stores.events, stores.read_models, "deferred").dispatch(last[0], request(last, "x", "c%d" % last_ok))
    after = stores.events.load("x").version
    if vm["status"] != "accepted" or after <= version or read_models_of(stores.read_models, "x") != sound:
        problems.append("the append after the rebuild: %r" % (vm,))
    generations = {name: getattr(stores.read_models, attribute).load("x").generation for name, attribute in zip(names, attributes)}
    open(go, "w").close()
    stdout, stderr = child.communicate()
    report = None
    try:
        report = json.loads(stdout.strip().splitlines()[-1])
    except Exception:  # noqa: BLE001 - the child failed
        problems.append("the other process failed: %s" % " | ".join(stderr.strip().splitlines()[-3:]))
    if report is not None:
        # what it held was at the stored position (the position alone would let it save), in the generation before the rebuild
        for name in damaged:
            if report["held"][name]["position"] != version:
                problems.append(
                    "the other process held %s at %d, the read model is at %d: the position does not fit, the test shows nothing" % (name, report["held"][name]["position"], version)
                )
            if report["held"][name]["generation"] == generations[name]:
                problems.append("the rebuild did not start a generation of %s" % name)
        if report["current"] is not False:
            problems.append("the other process saved what it read before the rebuild (its catch-up reports the read models as current)")
    # nothing of the damaged snapshot is stored: the read models are what the rebuild left
    if read_models_of(stores.read_models, "x") != sound:
        problems.append("after the other process's save the read models are %r, the rebuild left %r" % (read_models_of(stores.read_models, "x"), sound))
    # and a catch-up that reads again brings them to the end of the stream
    if not projector.catch_up("x") or read_models_of(stores.read_models, "x") != projected(stores, "x"):
        problems.append("after catching up the read models are not the projection of the stream")
    for name, got in read_models_of(stores.read_models, "x").items():
        if got["position"] != after:
            problems.append("read model %s is not at the end of the stream" % name)
    print(json.dumps({"ok": not problems, "problems": problems[:10], "damaged": len(damaged), "version": version, "after": after, "generations": generations}, sort_keys=True))


# ---------------------------------------------------------------- legacy (ADR-0059)
# The tables as the layers created them before generations (ADR-0057).
OLD_SCHEMA = """
CREATE TABLE IF NOT EXISTS domainc_appends (
  sequence INTEGER PRIMARY KEY AUTOINCREMENT,
  aggregate_id TEXT NOT NULL,
  from_version INTEGER NOT NULL,
  event_count INTEGER NOT NULL,
  command_id TEXT,
  UNIQUE (aggregate_id, command_id)
);
CREATE TABLE IF NOT EXISTS domainc_events (
  aggregate_id TEXT NOT NULL,
  version INTEGER NOT NULL,
  data TEXT NOT NULL,
  PRIMARY KEY (aggregate_id, version)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_read_models (
  name TEXT NOT NULL,
  aggregate_id TEXT NOT NULL,
  position INTEGER NOT NULL,
  data TEXT NOT NULL,
  PRIMARY KEY (name, aggregate_id)
) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS domainc_checkpoints (
  name TEXT PRIMARY KEY,
  sequence INTEGER NOT NULL
) WITHOUT ROWID;
"""


def legacy():
    problems = []
    path = tmp()
    connection = raw(path)

    def tables():
        return [r[0] for r in connection.execute("SELECT name FROM sqlite_master WHERE type = 'table' AND name LIKE 'domainc!_%' ESCAPE '!' ORDER BY name")]

    # a file of before: the old tables, filled by commands; no table of generations
    for statement in OLD_SCHEMA.split(";"):
        if statement.strip():
            connection.execute(statement)
    stores = app.sqlite_stores(connection)
    script = script_of()
    half = len(script) // 2
    for a in ("x", "y"):
        for i in range(half):
            controller_of(stores).dispatch(script[i][0], request(script[i], a, "c%d" % i))
    before = {a: read_models_of(stores.read_models, a) if names else {} for a in ("x", "y")}
    version = stores.events.load("x").version
    connection.execute("DROP TABLE domainc_read_model_generations")
    # nor of event schema fingerprints (ADR-0062: also later than the file)
    connection.execute("DROP TABLE domainc_event_schemas")
    # nor of the schema of events stored without one (ADR-0065: also later than the file)
    connection.execute("DROP TABLE domainc_legacy_event_schema")
    # nor of refusals (ADR-0067: also later than the file)
    connection.execute("DROP TABLE domainc_refusals")
    # nor of saga ids and saga inputs (ADR-0067 stage 3c)
    connection.execute("DROP TABLE domainc_saga_appends")
    connection.execute("DROP TABLE domainc_saga_inputs")
    if tables() != ["domainc_appends", "domainc_checkpoints", "domainc_events", "domainc_read_models"]:
        problems.append("the file of before has the tables %r" % (tables(),))
    connection.close()
    # opened by this version: the table of generations is added, nothing else changes
    connection = raw(path)
    stores = app.sqlite_stores(connection)
    if "domainc_read_model_generations" not in tables():
        problems.append("opening the file did not add the table of generations")
    if "domainc_event_schemas" not in tables():
        problems.append("opening the file did not add the table of event schema fingerprints")
    if "domainc_legacy_event_schema" not in tables():
        problems.append("opening the file did not add the table of the schema of events stored without one")
    if "domainc_refusals" not in tables():
        problems.append("opening the file did not add the table of refusals")
    for t in ("domainc_saga_appends", "domainc_saga_inputs"):
        if t not in tables():
            problems.append("opening the file did not add the table " + t)
    if stores.events.load("x").version != version or version == 0:
        problems.append("the events of the file are not read")
    for i in range(half, len(script)):
        if not names:
            controller_of(stores).dispatch(script[i][0], request(script[i], "x", "c%d" % i))
    if names:
        projector = mod("application.read_models").Projector(stores.events, stores.read_models)
        for a in ("x", "y"):
            if read_models_of(stores.read_models, a) != before[a]:
                problems.append("the read models of %s are not read as they were stored" % a)
            for name, attribute in zip(names, attributes):
                if getattr(stores.read_models, attribute).load(a).generation != 0:
                    problems.append("read model %s of %s is not in generation 0" % (name, a))
        # carrying on: commands save on top of the rows of before
        for i in range(half, len(script)):
            controller_of(stores).dispatch(script[i][0], request(script[i], "x", "c%d" % i))
        if read_models_of(stores.read_models, "x") != projected(stores, "x"):
            problems.append("after more commands the read models of x are not the projection of its stream")
        # a rebuild starts generation 1; what was read in generation 0 is no longer saved
        held = {attribute: getattr(stores.read_models, attribute).load("y") for attribute in attributes}
        if not projector.rebuild("y") or read_models_of(stores.read_models, "y") != before["y"]:
            problems.append("after rebuilding y its read models are not the projection of its stream")
        for name, attribute in zip(names, attributes):
            store = getattr(stores.read_models, attribute)
            if store.load("y").generation != 1:
                problems.append("after a rebuild read model %s of y is not in generation 1" % name)
            h = held[attribute]
            if h.snapshot is not None and store.save("y", h.generation, h.snapshot.position, h.snapshot):
                problems.append("a save of %s from before the rebuild was accepted" % name)
        everything = projector.rebuild_all()
        if tuple(everything) != (2, True) or read_models_of(stores.read_models, "x") != projected(stores, "x"):
            problems.append("rebuild_all on the file: %r" % (everything,))
    if stores.events.load("x").version <= version:
        problems.append("no command was accepted after opening the file")
    print(json.dumps({"ok": not problems, "problems": problems[:10], "version": version}, sort_keys=True))


{
    "race": race,
    "crash": crash,
    # only the kill points inside the rebuild (to try a mutation of the discard without the whole run)
    "crash-rebuild": crash,
    "rebuild": rebuild,
    "stale": stale,
    "legacy": legacy,
    "worker-race": worker_race,
    "worker-crash": worker_crash,
    "worker-stale": worker_stale,
}[mode]()
