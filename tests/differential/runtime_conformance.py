"""Compares a clean-architecture output with the runtime model (ADR-0050).
The fixtures are traces of DomainC.Runtime.exec, the model proved in Lean,
run on the IR evaluator: after every step they say what the stores must
contain. Here the same steps run on the generated layers:
  command    -> the generated controller (use case, execute, projector)
  save       -> the generated Projector
  readStream / readSnap -> a process refreshes its copy
  deliver    -> the generated Projector receives an earlier notification (ADR-0053)
  dispatch   -> a round of the generated Dispatcher (ADR-0055)
  crash      -> a process loses its copies (ADR-0051)
  loseReadModel -> the read model stores are replaced by empty ones
Each process sees the real in-memory stores through proxies that answer
reads from the process's copy (so a process can act on stale data, exactly
as in the model) and pass conditional writes through.

usage: runtime_conformance.py <parent dir of the package> <package name> <stem>.runtime.fixtures.json
"""
import dataclasses
import importlib
import json
import sys


def main() -> int:
    parent, package, fixtures_path = sys.argv[1], sys.argv[2], sys.argv[3]
    sys.path.insert(0, parent)
    mod = lambda name: importlib.import_module(package + "." + name)  # noqa: E731
    app = mod("main")
    stores = mod("adapters.gateways.in_memory_event_store")
    ports = mod("application.ports.event_store")
    schema = mod("adapters.schema")
    to_plain = mod("adapters.plain_json").to_plain
    with open(fixtures_path, encoding="utf-8") as f:
        fx = json.load(f)
    names = fx["readModels"]
    has_models = len(names) > 0
    read_models = mod("application.read_models") if has_models else None

    ident = "aggregate-1"
    failures = 0
    steps = 0
    seen = {}

    def fail(t, k, what, got, want):
        nonlocal failures
        failures += 1
        if failures <= 10:
            print("trace %d step %d: %s: got %s, want %s" % (t, k, what, json.dumps(got, sort_keys=True), json.dumps(want, sort_keys=True)), file=sys.stderr)

    class Proc:
        def __init__(self):
            self.known = ()
            self.snaps = {}

    class EventProxy:
        def __init__(self, proc, events):
            self.proc, self.events = proc, events

        def load(self, aggregate_id):
            return ports.EventStream(self.proc.known, len(self.proc.known))

        def append(self, aggregate_id, expected_version, evs, command_id=None):
            r = self.events.append(aggregate_id, expected_version, evs, command_id)
            if isinstance(r, ports.Appended):
                self.proc.known = tuple(self.proc.known) + tuple(evs)
            return r

        def find_command(self, aggregate_id, command_id):
            # which command ids are recorded is asked of the store itself (ADR-0052)
            return self.events.find_command(aggregate_id, command_id)

    class ModelProxy:
        def __init__(self, proc, name, stores):
            self.proc, self.name, self.stores = proc, name, stores

        def load(self, aggregate_id):
            return self.proc.snaps.get(self.name)

        def save(self, aggregate_id, expected_position, snapshot):
            # the store of the moment: a lost read model is a fresh store
            return self.stores[self.name].save(aggregate_id, expected_position, snapshot)

    class CurrentStore:
        """The read model store of the moment (a lost read model is a fresh store)."""

        def __init__(self, stores, name):
            self.stores, self.name = stores, name

        def load(self, aggregate_id):
            return self.stores[self.name].load(aggregate_id)

        def save(self, aggregate_id, expected_position, snapshot):
            return self.stores[self.name].save(aggregate_id, expected_position, snapshot)

    for t, trace in enumerate(fx["traces"]):
        events = stores.InMemoryEventStore()
        models = {}
        fields = []
        if has_models:
            real = app.in_memory_read_models()
            fields = [f.name for f in dataclasses.fields(real)]
            models = {name: getattr(real, field) for name, field in zip(names, fields)}
        procs = []
        for _ in range(fx["processes"]):
            p = Proc()
            event_proxy = EventProxy(p, events)
            if has_models:
                proxies = type(real)(**{field: ModelProxy(p, name, models) for name, field in zip(names, fields)})
                p.controller = app.create_controller(event_proxy, proxies)
                p.projector = read_models.Projector(event_proxy, proxies)
            else:
                p.controller = app.create_controller(event_proxy)
                p.projector = None
            procs.append(p)
        version = 0
        # ADR-0055: the generated dispatcher, on the stores of the moment (it reads fresh)
        dispatcher = None
        if has_models:
            current = type(real)(**{field: CurrentStore(models, name) for name, field in zip(names, fields)})
            dispatcher = app.create_dispatcher(events, current)
        # ADR-0053: the notification of every accepted append (version before, events)
        notifications = []
        for k, step in enumerate(trace["steps"]):
            # the dispatcher is a process of its own (it has no copies kept between steps)
            p = procs[step["proc"]] if step["proc"] < len(procs) else None
            steps += 1
            op = step["op"]
            if op == "readStream":
                p.known = tuple(events.load(ident).events)
            elif op == "readSnap":
                for name in names:
                    p.snaps[name] = models[name].load(ident)
            elif op == "save":
                if p.projector is not None:
                    p.projector.project(ident, -1, ())
            elif op == "dispatch":
                r = dispatcher.run_once()
                seen[step["outcome"]] = seen.get(step["outcome"], 0) + 1
                if (r.changes > 0) != (step["outcome"] == "dispatched") or not r.current:
                    fail(t, k, "dispatcher round", [r.changes, r.checkpoint, r.current], step["outcome"])
            elif op == "deliver":
                # a notification arrives (again, late, or out of order). If it fits the
                # process's snapshots it is applied as it is, and the process then knows
                # the stream up to its end; otherwise the Projector catches up from what
                # the process knows.
                n_from, n_events = notifications[step["message"]]
                fits = all((0 if p.snaps.get(name) is None else p.snaps[name].position) == n_from for name in names)
                if fits:
                    p.known = tuple(events.load(ident).events)[: n_from + len(n_events)]
                if (step["outcome"] == "delivered") != fits:
                    fail(t, k, "whether the notification fits", fits, step["outcome"])
                seen[step["outcome"]] = seen.get(step["outcome"], 0) + 1
                p.projector.project(ident, n_from, n_events)
            elif op == "crash":
                # the process restarts with nothing in hand; what it wrote stays stored
                p.known = ()
                p.snaps = {}
            elif op == "loseReadModel":
                # the stored read models are gone (fresh stores); the events are not
                if has_models:
                    lost = app.in_memory_read_models()
                    for name, field in zip(names, fields):
                        models[name] = getattr(lost, field)
            elif op == "command":
                request = dict(step["request"])
                request[fx["idField"]] = ident
                if "commandId" in step:
                    request[fx["commandIdField"]] = step["commandId"]
                vm = p.controller.dispatch(step["useCase"], request)
                seen[step["outcome"]] = seen.get(step["outcome"], 0) + 1
                if vm["status"] != step["outcome"]:
                    fail(t, k, "status of " + step["useCase"], vm, step["outcome"])
                if vm["status"] == "accepted":
                    after = tuple(events.load(ident).events)
                    notifications.append((version, after[version:]))
            else:
                fail(t, k, "unknown step", op, "readStream | readSnap | save | command | deliver | dispatch | crash | loseReadModel")
            # what the stores contain now
            stream = events.load(ident)
            want = step["expect"]
            if stream.version != want["version"]:
                fail(t, k, "version", stream.version, want["version"])
            appended = [to_plain(schema.EVENT, e) for e in tuple(stream.events)[version:]]
            if appended != want["appended"]:
                fail(t, k, "appended events", appended, want["appended"])
            version = stream.version
            for name in names:
                w = want["readModels"][name]
                snapshot = models[name].load(ident)
                if snapshot is None:
                    if w["position"] != 0:
                        fail(t, k, "read model " + name, {"position": 0}, w)
                else:
                    got = {"position": snapshot.position, "model": to_plain(schema.READ_MODELS[name], snapshot.model)}
                    if got != w:
                        fail(t, k, "read model " + name, got, w)
    # ADR-0052: a use case given a command id refuses a store that cannot record
    # command ids (it would apply a re-sent command twice without saying so);
    # the same store works for requests without a command id.
    without_command_ids = "not checked"
    first = next((s for t in fx["traces"] for s in t["steps"] if s["op"] == "command" and s["outcome"] == "accepted"), None)
    if first is not None:
        real_store = stores.InMemoryEventStore()

        class Old:
            def load(self, aggregate_id):
                return real_store.load(aggregate_id)

            def append(self, aggregate_id, expected_version, evs):
                return real_store.append(aggregate_id, expected_version, evs)

        controller = app.create_controller(Old(), app.in_memory_read_models()) if has_models else app.create_controller(Old())
        refused = False
        request = dict(first["request"])
        request[fx["idField"]] = "a"
        try:
            controller.dispatch(first["useCase"], dict(request, **{fx["commandIdField"]: "k"}))
        except RuntimeError:
            refused = True
        plain = controller.dispatch(first["useCase"], request)
        ok = refused and plain["status"] == "accepted" and real_store.load("a").version > 0
        without_command_ids = "refused with an id, works without" if ok else "WRONG"
    # ADR-0055: commands that leave the read models to a dispatcher, and a
    # dispatcher that meets an aggregate it cannot bring up to date.
    dispatcher_check = "not checked"
    if has_models and first is not None:
        problems = []
        real_events = stores.InMemoryEventStore()
        rms = app.in_memory_read_models()
        rm_fields = [f.name for f in dataclasses.fields(rms)]
        blocked = [False]

        class Guarded:
            def __init__(self, inner):
                self.inner = inner

            def load(self, aggregate_id):
                return self.inner.load(aggregate_id)

            def save(self, aggregate_id, expected_position, snapshot):
                if blocked[0] and aggregate_id == "b":
                    raise RuntimeError("read model store is down for b")
                return self.inner.save(aggregate_id, expected_position, snapshot)

        guarded = type(rms)(**{f: Guarded(getattr(rms, f)) for f in rm_fields})
        checkpoints = mod("adapters.gateways.in_memory_checkpoint_store").InMemoryCheckpointStore()
        deferred_controller = app.create_controller(real_events, rms, "deferred")
        d = app.create_dispatcher(real_events, guarded, checkpoints)

        def position(a):
            return min((0 if getattr(rms, f).load(a) is None else getattr(rms, f).load(a).position) for f in rm_fields)

        for a in ("a", "b"):
            req = dict(first["request"])
            req[fx["idField"]] = a
            vm = deferred_controller.dispatch(first["useCase"], req)
            if vm["status"] != "accepted" or vm.get("readModelsCurrent") is not False:
                problems.append("deferred command on " + a + ": " + json.dumps(vm, sort_keys=True))
        len_a = real_events.load("a").version
        len_b = real_events.load("b").version
        if position("a") != 0 or position("b") != 0:
            problems.append("a deferred command updated a read model")
        blocked[0] = True
        r1 = d.run_once()
        if (r1.changes, r1.checkpoint, r1.current) != (2, 1, False):
            problems.append("round with b blocked: " + repr(r1))
        if position("a") != len_a or position("b") != 0:
            problems.append("after the blocked round: a must be current, b untouched")
        if checkpoints.load("read-models") != 1:
            problems.append("the checkpoint moved past a change that was not applied")
        blocked[0] = False
        r2 = d.run_once()
        if (r2.changes, r2.checkpoint, r2.current) != (1, 2, True):
            problems.append("round after b recovered: " + repr(r2))
        if position("b") != len_b:
            problems.append("b was not brought up to date")
        r3 = d.run_once()
        if (r3.changes, r3.checkpoint, r3.current) != (0, 2, True):
            problems.append("idle round: " + repr(r3))

        class NoChanges:
            def load(self, aggregate_id):
                return real_events.load(aggregate_id)

            def append(self, aggregate_id, expected_version, evs):
                return real_events.append(aggregate_id, expected_version, evs)

        try:
            app.create_dispatcher(NoChanges(), rms).run_once()
            problems.append("a store without changes_since was accepted")
        except RuntimeError:
            pass
        dispatcher_check = "ok" if not problems else "; ".join(problems)
    out = {"traces": len(fx["traces"]), "steps": steps, "failures": failures, "outcomes": seen, "withoutCommandIds": without_command_ids, "dispatcherCheck": dispatcher_check}
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
