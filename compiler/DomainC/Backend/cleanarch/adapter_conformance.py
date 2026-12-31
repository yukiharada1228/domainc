

# ---- the same for every domain from here on ----


@dataclass
class StoreSet:
    """The stores under test, over one storage.

    read_models: the layout's `ReadModelStores`; required when the domain has
      read models.
    checkpoints: checked when given; the dispatcher of the traces uses it.
    reopen: the same storage opened again, as a restarted process or a second
      connection would open it. Without it the durability checks are skipped,
      and the concurrent writers of the checks share one set of stores.
    check_event_schemas: optional (ADR-0062): checks the event schema
      fingerprints recorded in the storage against those given (versions 1 to
      k, in order), records those missing, and raises, recording nothing, when
      a version is recorded with another fingerprint or a version not given is
      recorded. The generated SQLite stores do it when opened
      (`check_event_schemas` of `adapters.gateways.sqlite`, with the layer's
      `EVENT_SCHEMA_FINGERPRINTS`).
    legacy_event_schema: optional (ADR-0065): checks the fingerprints as
      `check_event_schemas` does and returns the event schema of the events
      stored without one (versions 1 and 2 of the stored shape), deciding and
      recording it when none is recorded; its second argument, the domain's
      `legacy_event_schema` (or None), is refused (raises, recording nothing)
      when another one is recorded. None when the fingerprints are empty. The
      generated SQLite stores do it when opened (`check_event_schemas` of
      `adapters.gateways.sqlite` with its third argument).
    """

    events: Any
    read_models: Any = None
    checkpoints: Any = None
    reopen: Optional[Callable[[], "StoreSet"]] = None
    close: Optional[Callable[[], None]] = None
    check_event_schemas: Optional[Callable[[Sequence[EventSchemaFingerprint]], None]] = None
    legacy_event_schema: Optional[Callable[[Sequence[EventSchemaFingerprint], Optional[int]], Optional[int]]] = None


# Makes new, empty stores. Called once per trace and once per check.
Subject = Callable[[], StoreSet]


@dataclass(frozen=True)
class Check:
    id: str
    requirement: str  # the requirement on adapters this check is about
    status: str  # "passed" | "failed" | "skipped"
    detail: str  # why it failed or was skipped


@dataclass(frozen=True)
class Report:
    ok: bool  # no step of a trace differs from the model and no check failed
    traces: int
    steps: int
    failures: int  # steps of the traces after which the stores differ from the model
    outcomes: Dict[str, int]
    checks: Sequence[Check]
    messages: Sequence[str]  # the first differences, for a person to read


def _show(v: Any) -> str:
    try:
        return json.dumps(v, sort_keys=True)
    except TypeError:
        return repr(v)


def _store_of(stores: Any, name: str) -> Any:
    for n, attribute in READ_MODELS:
        if n == name:
            return getattr(stores, attribute)
    raise KeyError(name)


def _event_plain(e: Any) -> Any:
    return to_plain(schema.EVENT, e)


def _events_plain(es: Sequence[Any]) -> List[Any]:
    return [_event_plain(e) for e in es]


def _open(subject: Subject) -> StoreSet:
    s = subject()
    if READ_MODELS and s.read_models is None:
        raise ValueError("the domain has read models: the stores under test need `read_models`")
    return s


def in_memory() -> StoreSet:
    """The in-memory stores of the layout, as a subject."""
    events: Any = InMemoryEventStore()
    stores = _in_memory_models()
    if stores is None:
        return StoreSet(events=events)
    return StoreSet(events=events, read_models=stores, checkpoints=_in_memory_checkpoints())


class _Tally:
    def __init__(self) -> None:
        self.steps = 0
        self.failures = 0
        self.outcomes: Dict[str, int] = {}
        self.messages: List[str] = []

    def note(self, message: str) -> None:
        if len(self.messages) < 20:
            self.messages.append(message)

    def fail(self, t: int, k: int, what: str, got: Any, want: Any) -> None:
        self.failures += 1
        self.note("trace %d step %d: %s: got %s, want %s" % (t, k, what, _show(got), _show(want)))

    def saw(self, outcome: Optional[str]) -> None:
        if outcome is not None:
            self.outcomes[outcome] = self.outcomes.get(outcome, 0) + 1


def _position(stored: Any) -> int:
    """The position of what a store answered (or of nothing read yet)."""
    return 0 if stored is None or stored.snapshot is None else int(stored.snapshot.position)


class _Proc:
    def __init__(self) -> None:
        self.known: Tuple[Any, ...] = ()
        self.snaps: Dict[str, Any] = {}
        self.controller: Any = None
        self.projector: Any = None


class _EventProxy:
    """Reads are answered from the process's copy; the conditional write goes
    to the store itself."""

    def __init__(self, proc: _Proc, events: Any) -> None:
        self._proc, self._events = proc, events
        # which command ids are recorded is asked of the store itself
        if getattr(events, "find_command", None) is not None:
            self.find_command = events.find_command

    def load(self, aggregate_id: str) -> Any:
        return ports.EventStream(self._proc.known, len(self._proc.known))

    def append(self, aggregate_id: str, expected_version: int, evs: Sequence[Any], command_id: Optional[str] = None) -> Any:
        r = self._events.append(aggregate_id, expected_version, evs, command_id)
        if isinstance(r, ports.Appended):
            self._proc.known = tuple(self._proc.known) + tuple(evs)
        return r


class _ModelProxy:
    def __init__(self, proc: _Proc, name: str, store: Any) -> None:
        self._proc, self._name, self._store = proc, name, store
        if getattr(store, "discard", None) is not None:
            self.discard = self._discard

    def _discard(self, aggregate_id: str) -> None:
        # a process that discards the read model then reads what is left: nothing, in the new generation
        self._store.discard(aggregate_id)
        self._proc.snaps[self._name] = self._store.load(aggregate_id)

    def load(self, aggregate_id: str) -> Any:
        # a process that has read nothing holds no snapshot, of generation 0
        held = self._proc.snaps.get(self._name)
        return read_model_ports.StoredReadModel(0, None) if held is None else held

    def save(self, aggregate_id: str, expected_generation: int, expected_position: int, snapshot: Any) -> bool:
        return bool(self._store.save(aggregate_id, expected_generation, expected_position, snapshot))


def _replay(fx: Any, subject: Subject, tally: _Tally) -> None:
    """The traces of the runtime model on the generated layers over the stores
    under test. Every process sees the stores through proxies that answer reads
    from the process's own copy (so it can act on stale data, as in the model)
    and pass the conditional writes through to the stores. After every step the
    stores must contain what the model says."""
    ident = "aggregate-1"
    names = [name for name, _ in READ_MODELS]
    for t, trace in enumerate(fx["traces"]):
        s = _open(subject)
        events, models = s.events, s.read_models
        procs: List[_Proc] = []
        for _ in range(fx["processes"]):
            p = _Proc()
            event_proxy = _EventProxy(p, events)
            proxies = None
            if models is not None:
                proxies = _stores({attribute: _ModelProxy(p, name, getattr(models, attribute)) for name, attribute in READ_MODELS})
                p.projector = _projector(event_proxy, proxies)
            p.controller = _controller(event_proxy, proxies, "sync")
            procs.append(p)
        # the dispatcher works on the stores themselves (it reads fresh)
        dispatcher = None if models is None else _dispatcher(events, models, s.checkpoints)
        # the notification of every accepted append (version before, events)
        notifications: List[Tuple[int, Tuple[Any, ...]]] = []
        version = 0
        for k, step in enumerate(trace["steps"]):
            q = procs[step["proc"]] if step["proc"] < len(procs) else None
            tally.steps += 1
            op = step["op"]
            outcome = step.get("outcome")
            want = step["expect"]
            try:
                if op == "readStream" and q is not None:
                    q.known = tuple(events.load(ident).events)
                elif op == "readSnap" and q is not None:
                    for name in names:
                        q.snaps[name] = _store_of(models, name).load(ident)
                elif op == "save" and q is not None:
                    if q.projector is not None:
                        q.projector.project(ident, -1, ())
                elif op == "dispatch" and dispatcher is not None:
                    r = dispatcher.run_once()
                    tally.saw(outcome)
                    if (r.changes > 0) != (outcome == "dispatched") or not r.current:
                        tally.fail(t, k, "dispatcher round", [r.changes, r.checkpoint, r.current], outcome)
                elif op == "deliver" and q is not None and q.projector is not None:
                    # a notification arrives (again, late, or out of order). If it
                    # fits the process's snapshots it is applied as it is, and the
                    # process then knows the stream up to its end; otherwise the
                    # Projector catches up from what the process knows.
                    n_from, n_events = notifications[step["message"]]
                    fits = all(_position(q.snaps.get(name)) == n_from for name in names)
                    if fits:
                        q.known = tuple(events.load(ident).events)[: n_from + len(n_events)]
                    if (outcome == "delivered") != fits:
                        tally.fail(t, k, "whether the notification fits", fits, outcome)
                    tally.saw(outcome)
                    q.projector.project(ident, n_from, n_events)
                elif op == "crash" and q is not None:
                    # the process restarts with nothing in hand; what it wrote stays stored
                    q.known = ()
                    q.snaps = {}
                elif op == "damageReadModel" and models is not None:
                    # ADR-0058: the stored read models are replaced by what the model says
                    # they now are (damage of some kind), in the generation they are in
                    for name in names:
                        w = want["readModels"][name]
                        store = _store_of(models, name)
                        now = store.load(ident)
                        damaged = read_model_ports.ReadModelSnapshot(from_plain(MODEL_DESCS[name], w["model"]), w["position"])
                        if not store.save(ident, now.generation, _position(now), damaged):
                            raise RuntimeError("a save at the generation and position just read was refused")
                    tally.saw(outcome)
                elif op == "rebuild" and q is not None and q.projector is not None:
                    # ADR-0058: the process discards the read models and catches up from nothing, reading the stream now
                    q.known = tuple(events.load(ident).events)
                    q.projector.rebuild(ident)
                    tally.saw(outcome)
                elif op == "loseReadModel":
                    # the stored read models are gone (discarded); the events are not
                    for name in names:
                        _store_of(models, name).discard(ident)
                elif op == "command" and q is not None:
                    request = dict(step["request"])
                    request[fx["idField"]] = ident
                    if "commandId" in step:
                        request[fx["commandIdField"]] = step["commandId"]
                    vm = q.controller.dispatch(step["useCase"], request)
                    tally.saw(outcome)
                    if vm["status"] != outcome:
                        tally.fail(t, k, "status of " + step["useCase"], vm, outcome)
                    if vm["status"] == "accepted":
                        after = tuple(events.load(ident).events)
                        notifications.append((version, after[version:]))
                else:
                    tally.fail(t, k, "a step this version does not know", op, "readStream | readSnap | save | command | deliver | dispatch | crash | loseReadModel | damageReadModel | rebuild")
                # what the stores contain now
                stream = events.load(ident)
                if stream.version != want["version"]:
                    tally.fail(t, k, "version", stream.version, want["version"])
                appended = _events_plain(tuple(stream.events)[version:])
                if appended != want["appended"]:
                    tally.fail(t, k, "appended events", appended, want["appended"])
                version = stream.version
                for name in names:
                    w = want["readModels"][name]
                    snapshot = _store_of(models, name).load(ident).snapshot
                    if snapshot is None:
                        if w["position"] != 0:
                            tally.fail(t, k, "read model " + name, {"position": 0}, w)
                    else:
                        got = {"position": snapshot.position, "model": to_plain(MODEL_DESCS[name], snapshot.model)}
                        if got != w:
                            tally.fail(t, k, "read model " + name, got, w)
            except Exception as ex:  # noqa: BLE001 - an adapter that raises differs from the model
                tally.fail(t, k, op + " raised", repr(ex), "no exception")
        if s.close is not None:
            s.close()


class _Mismatch(Exception):
    pass


class _Skip(Exception):
    pass


def _expect(condition: bool, what: str) -> None:
    if not condition:
        raise _Mismatch(what)


def _samples(fx: Any) -> Tuple[List[Any], Dict[str, List[Any]]]:
    """Events and read models to store: taken from the traces (a store does not
    look into them, so any will do)."""
    events: List[Any] = []
    models: Dict[str, List[Any]] = {name: [] for name, _ in READ_MODELS}
    seen = set()
    for trace in fx["traces"]:
        for step in trace["steps"]:
            for plain in step["expect"]["appended"]:
                if len(events) < 12:
                    events.append(from_plain(schema.EVENT, plain))
            for name, _ in READ_MODELS:
                w = step["expect"]["readModels"].get(name, {})
                key = name + _show(w.get("model"))
                if "model" not in w or key in seen:
                    continue
                seen.add(key)
                if len(models[name]) < 12:
                    models[name].append(from_plain(MODEL_DESCS[name], w["model"]))
    return events, models


def _together(calls: Sequence[Callable[[], Any]]) -> List[Any]:
    """Runs the calls at the same time (one thread each); an exception of one is raised."""
    barrier = threading.Barrier(len(calls))
    results: List[Any] = [None] * len(calls)
    errors: List[BaseException] = []

    def work(i: int) -> None:
        try:
            barrier.wait(timeout=30)
            results[i] = calls[i]()
        except BaseException as ex:  # noqa: BLE001 - reported below
            errors.append(ex)

    threads = [threading.Thread(target=work, args=(i,)) for i in range(len(calls))]
    for th in threads:
        th.start()
    for th in threads:
        th.join()
    if errors:
        raise errors[0]
    return results


_N = 6


def _direct_checks(fx: Any, subject: Subject, checks: List[Check]) -> None:
    """The requirements on adapters, one check each, on the stores directly."""
    evs, mods = _samples(fx)

    def ev(i: int) -> Any:
        return evs[i % len(evs)]

    def run(ident: str, requirement: str, body: Callable[[StoreSet], None]) -> None:
        s: Optional[StoreSet] = None
        try:
            if not evs:
                raise _Mismatch("the traces append no event to store")
            s = _open(subject)
            body(s)
            checks.append(Check(ident, requirement, "passed", ""))
        except _Skip as ex:
            checks.append(Check(ident, requirement, "skipped", str(ex)))
        except _Mismatch as ex:
            checks.append(Check(ident, requirement, "failed", str(ex)))
        except Exception as ex:  # noqa: BLE001 - an adapter that raises fails the check
            checks.append(Check(ident, requirement, "failed", "raised: " + repr(ex)))
        try:
            if s is not None and s.close is not None:
                s.close()
        except Exception:  # noqa: BLE001 - closing is not what is checked
            pass

    def writers(s: StoreSet, n: int) -> List[StoreSet]:
        """One set of stores per concurrent writer: other connections when the subject can reopen."""
        return [s if s.reopen is None else s.reopen() for _ in range(n)]

    def find_of(es: Any) -> Any:
        return getattr(es, "find_command", None)

    def changes_of(es: Any) -> Any:
        return getattr(es, "changes_since", None)

    def all_or_nothing(s: StoreSet) -> None:
        es = s.events
        ids = find_of(es) is not None
        first = es.append("a", 0, (ev(0), ev(1), ev(2)), "k1" if ids else None)
        _expect(isinstance(first, ports.Appended) and first.version == 3, "an append of 3 events to an empty stream returned %r" % (first,))
        stream = es.load("a")
        _expect(_events_plain(stream.events) == _events_plain((ev(0), ev(1), ev(2))), "after appending 3 events the stream holds " + _show(_events_plain(stream.events)))
        refused = es.append("a", 1, (ev(3), ev(4)), "k2" if ids else None)
        _expect(isinstance(refused, ports.VersionConflict), "an append expecting version 1 on a stream at 3 returned %r" % (refused,))
        _expect(len(es.load("a").events) == 3, "a refused append left events in the stream")
        if ids:
            _expect(es.find_command("a", "k2") is None, "a refused append recorded its command id")
            again = es.append("a", 3, (ev(3),), "k2")
            _expect(isinstance(again, ports.Appended), "after a refused append, the same command id at the right version returned %r" % (again,))
        if changes_of(es) is not None:
            n = len(es.changes_since(0))
            _expect(n == (2 if ids else 1), "changes_since lists %d appends; the refused one must not be listed" % n)

    def conditional_append(s: StoreSet) -> None:
        es = s.events
        _expect(isinstance(es.append("a", 0, (ev(0),)), ports.Appended), "an append at version 0 to an empty stream was refused")
        for stale in (0, 5):
            r = es.append("a", stale, (ev(1),))
            _expect(isinstance(r, ports.VersionConflict) and r.actual_version == 1, "an append expecting version %d on a stream at 1 returned %r" % (stale, r))
        _expect(es.load("a").version == 1, "a refused append changed the stream")
        ws = writers(s, _N)
        for at in (0, 1):
            results = _together([lambda w=w, i=i, at=at: w.events.append("c", at, (ev(i),)) for i, w in enumerate(ws)])  # type: ignore[misc]
            won = len([r for r in results if isinstance(r, ports.Appended)])
            _expect(won == 1, "%d writers appended at version %d at the same time: %d were accepted (exactly one must be)" % (_N, at, won))
            v = es.load("c").version
            _expect(v == at + 1, "after %d writers at version %d the stream is at %d" % (_N, at, v))

    def version_counts_events(s: StoreSet) -> None:
        es = s.events
        empty = es.load("a")
        _expect(empty.version == 0 and len(empty.events) == 0, "an unknown aggregate loads as version %r with %d events" % (empty.version, len(empty.events)))
        at = 0
        everything: List[Any] = []
        for size in (2, 1, 3):
            batch = tuple(ev(at + i) for i in range(size))
            r = es.append("a", at, batch)
            at += size
            everything.extend(batch)
            _expect(isinstance(r, ports.Appended) and r.version == at, "after %d events an append returned %r" % (at, r))
        stream = es.load("a")
        _expect(stream.version == 6 and len(stream.events) == 6, "6 events appended: version %r, %d events" % (stream.version, len(stream.events)))
        _expect(_events_plain(stream.events) == _events_plain(everything), "the events are not in the order they were appended")
        _expect(es.load("b").version == 0, "appending to one aggregate changed another")

    def durable(s: StoreSet) -> None:
        if s.reopen is None:
            raise _Skip("the subject has no `reopen` (nothing to restart)")
        es = s.events
        ids = find_of(es) is not None
        es.append("a", 0, (ev(0), ev(1)), "k1" if ids else None)
        es.append("b", 0, (ev(2),))
        changes = None if changes_of(es) is None else list(es.changes_since(0))
        again = s.reopen().events
        stream = again.load("a")
        _expect(stream.version == 2 and _events_plain(stream.events) == _events_plain((ev(0), ev(1))), "after reopening, the stream holds " + _show(_events_plain(stream.events)))
        if ids and find_of(again) is not None:
            found = again.find_command("a", "k1")
            _expect(found is not None and _events_plain(found) == _events_plain((ev(0), ev(1))), "after reopening, the command id is not recorded")
        if changes is not None and changes_of(again) is not None:
            _expect(list(again.changes_since(0)) == changes, "after reopening, changes_since lists other appends")
        _expect(isinstance(again.append("a", 2, (ev(3),)), ports.Appended), "after reopening, an append at the stored version was refused")

    def command_ids(s: StoreSet) -> None:
        es = s.events
        if find_of(es) is None:
            raise _Skip("the store has no `find_command` (usable only for requests without a command id)")
        _expect(es.find_command("a", "k") is None, "an id never used is reported as recorded")
        _expect(isinstance(es.append("a", 0, (ev(0), ev(1)), "k"), ports.Appended), "an append with a command id was refused")
        found = es.find_command("a", "k")
        _expect(found is not None and _events_plain(found) == _events_plain((ev(0), ev(1))), "find_command returned %r" % (found,))
        before = 0 if changes_of(es) is None else len(es.changes_since(0))
        resent = es.append("a", 2, (ev(2),), "k")
        _expect(isinstance(resent, ports.Duplicate) and _events_plain(resent.events) == _events_plain((ev(0), ev(1))), "the same command id again returned %r" % (resent,))
        _expect(es.load("a").version == 2, "a re-sent command id appended events")
        if changes_of(es) is not None:
            _expect(len(es.changes_since(0)) == before, "a re-sent command id is listed as an append")
        _expect(es.find_command("b", "k") is None, "a command id of one aggregate is reported for another")
        _expect(isinstance(es.append("b", 0, (ev(3),), "k"), ports.Appended), "the same command id on another aggregate was refused (ids are per aggregate)")
        _expect(isinstance(es.append("a", 2, (ev(4),), "k2"), ports.Appended), "another command id was refused")

    def refusals(s: StoreSet) -> None:
        es = s.events
        if getattr(es, "refuse", None) is None or getattr(es, "is_refused", None) is None:
            raise _Skip("the store has no `refuse` / `is_refused` (usable only for commands that do not ask to record a refusal)")
        _expect(isinstance(es.append("a", 0, (ev(0),)), ports.Appended), "an append to an empty stream was refused")
        _expect(not es.is_refused("a", "r"), "an id never used is reported as refused")
        stale = es.refuse("a", 0, "r")
        _expect(isinstance(stale, ports.VersionConflict) and stale.actual_version == 1, "a refusal expecting version 0 on a stream at 1 returned %r" % (stale,))
        _expect(not es.is_refused("a", "r"), "a refusal at the wrong version was recorded")
        first = es.refuse("a", 1, "r")
        _expect(isinstance(first, ports.Appended) and first.version == 1, "a refusal at the stream's version returned %r" % (first,))
        _expect(es.is_refused("a", "r"), "a recorded refusal is not reported")
        _expect(es.load("a").version == 1, "a refusal changed the stream")
        again = es.refuse("a", 1, "r")
        _expect(isinstance(again, ports.Refused), "the same refusal again returned %r" % (again,))
        applied = es.append("a", 1, (ev(1),), "r")
        _expect(isinstance(applied, ports.Refused), "an append with a refused id returned %r" % (applied,))
        _expect(es.load("a").version == 1, "a refused id appended events")
        _expect(not es.is_refused("b", "r"), "a refusal of one aggregate is reported for another")
        _expect(isinstance(es.append("a", 1, (ev(2),), "k"), ports.Appended), "an append with another id was refused")
        late = es.refuse("a", 2, "k")
        _expect(isinstance(late, ports.Duplicate), "a refusal of an applied id returned %r" % (late,))
        _expect(not es.is_refused("a", "k"), "an applied id is reported as refused")

    def saga_ids(s: StoreSet) -> None:
        es = s.events
        if getattr(es, "saga_changes_since", None) is None:
            raise _Skip("the store has no `saga_changes_since` (usable only for requests without a saga id)")
        _expect(len(es.saga_changes_since(0)) == 0, "an empty store lists appends with a saga id")
        _expect(isinstance(es.append("a", 0, (ev(0),)), ports.Appended), "an append to an empty stream was refused")
        _expect(isinstance(es.append("b", 0, (ev(1), ev(2)), None, saga_id="s1"), ports.Appended), "an append with a saga id was refused")
        _expect(not isinstance(es.append("b", 0, (ev(3),), None, saga_id="s2"), ports.Appended), "an append at the wrong version was accepted")
        _expect(isinstance(es.append("a", 1, (ev(3),), "k", saga_id="s2"), ports.Appended), "an append with a command id and a saga id was refused")
        _expect(not isinstance(es.append("a", 2, (ev(4),), "k", saga_id="s3"), ports.Appended), "a re-sent command id was appended again")
        listed = list(es.saga_changes_since(0))
        plain = [(c.aggregate_id, c.saga_id, c.version, _events_plain(c.events)) for c in listed]
        want = [("b", "s1", 0, _events_plain((ev(1), ev(2)))), ("a", "s2", 1, _events_plain((ev(3),)))]
        _expect(plain == want, "two accepted appends with a saga id: saga_changes_since(0) lists %r" % (plain,))
        if changes_of(es) is not None:
            seq = [c.sequence for c in es.changes_since(0)]
            _expect([c.sequence for c in listed] == seq[1:3], "the sequence numbers %r are not those of changes_since %r" % ([c.sequence for c in listed], seq))
        first = listed[0].sequence if listed else 0
        _expect(
            [(c.sequence, c.aggregate_id, c.saga_id) for c in es.saga_changes_since(first)] == [(c.sequence, c.aggregate_id, c.saga_id) for c in listed[1:]],
            "saga_changes_since(n) must list exactly the appends with a saga id after n",
        )
        if s.reopen is not None:
            again = s.reopen().events
            if getattr(again, "saga_changes_since", None) is not None:
                _expect(
                    [(c.sequence, c.aggregate_id, c.saga_id, c.version, _events_plain(c.events)) for c in again.saga_changes_since(0)]
                    == [(c.sequence, c.aggregate_id, c.saga_id, c.version, _events_plain(c.events)) for c in listed],
                    "after reopening, saga_changes_since lists other appends",
                )

    def changes(s: StoreSet) -> None:
        es = s.events
        if changes_of(es) is None:
            raise _Skip("the store has no `changes_since` (usable only without a dispatcher)")
        _expect(len(es.changes_since(0)) == 0, "an empty store lists changes")
        es.append("a", 0, (ev(0),))
        es.append("b", 0, (ev(1), ev(2)))
        es.append("a", 0, (ev(3),))
        es.append("a", 1, (ev(4),))
        listed = list(es.changes_since(0))
        _expect([c.aggregate_id for c in listed] == ["a", "b", "a"], "three accepted appends (a, b, a) and one refused: changes_since(0) lists %r" % (listed,))
        seq = [c.sequence for c in listed]
        _expect(all(type(x) is int and x > (0 if i == 0 else seq[i - 1]) for i, x in enumerate(seq)), "the sequence numbers %r are not increasing integers above 0" % (seq,))
        _expect(list(es.changes_since(seq[0])) == listed[1:], "changes_since(n) must list exactly the appends after n")
        _expect(len(es.changes_since(seq[2])) == 0, "changes_since(the last sequence number) must be empty")

    run("eventStore.allOrNothing", "event store: the events of one append (and its command id) become visible together or not at all", all_or_nothing)
    run("eventStore.conditionalAppend", "event store: an append happens only at the expected version; check and write are one step", conditional_append)
    run("eventStore.versionCountsEvents", "event store: the version of a stream is the number of its events", version_counts_events)
    run("eventStore.durable", "event store: what is stored is not lost", durable)
    run("eventStore.commandIds", "event store: a command id is recorded with its append; an id already recorded appends nothing", command_ids)
    run(
        "eventStore.refusals",
        "event store: a refusal is recorded with its command id, at the expected version only; an id recorded as refused or applied is never recorded again, and a refused id is never applied (optional; ADR-0067)",
        refusals,
    )
    run(
        "eventStore.sagaIds",
        "event store: a saga id is recorded with its append; sagaChangesSince lists exactly the appends recorded with one, in order, with their events, the version before them and the sequence numbers of changesSince (optional; ADR-0067)",
        saga_ids,
    )
    run("eventStore.changes", "event store: changesSince lists every append once, in order, with increasing sequence numbers", changes)

    snapshot_of = read_model_ports.ReadModelSnapshot if read_model_ports is not None else None

    for name, _attribute in READ_MODELS:
        ms = mods[name]

        def model(i: int, ms: List[Any] = ms) -> Any:
            return ms[i % len(ms)]

        def plain(snapshot: Any, name: str = name) -> Any:
            return None if snapshot is None else {"position": snapshot.position, "model": to_plain(MODEL_DESCS[name], snapshot.model)}

        def snap(i: int, position: int, model: Callable[[int], Any] = model) -> Any:
            assert snapshot_of is not None
            return snapshot_of(model(i), position)

        def store(s: StoreSet, name: str = name) -> Any:
            return _store_of(s.read_models, name)

        def none(stored: Any, generation: int) -> bool:
            return bool(stored.generation == generation and stored.snapshot is None)

        def conditional_save(s: StoreSet, ms: List[Any] = ms, plain: Any = plain, snap: Any = snap, store: Any = store) -> None:
            _expect(len(ms) > 0, "the traces hold no read model to store")
            st = store(s)
            _expect(none(st.load("a"), 0), "an unknown aggregate loads as %r (generation 0 and no snapshot are expected)" % (st.load("a"),))
            _expect(not st.save("a", 0, 1, snap(0, 2)), "a save expecting position 1 on an empty store was accepted")
            _expect(none(st.load("a"), 0), "a refused save stored something")
            _expect(bool(st.save("a", 0, 0, snap(0, 1))), "a save expecting position 0 on an empty store was refused")
            _expect(plain(st.load("a").snapshot) == plain(snap(0, 1)), "the stored snapshot is not the one saved")
            for stale in (0, 2):
                _expect(not st.save("a", 0, stale, snap(1, 5)), "a save expecting position %d on a read model at 1 was accepted" % stale)
            _expect(plain(st.load("a").snapshot) == plain(snap(0, 1)), "a refused save changed the stored snapshot")
            _expect(bool(st.save("a", 0, 1, snap(1, 3))), "a save at the stored position was refused")
            _expect(plain(st.load("a").snapshot) == plain(snap(1, 3)), "the stored snapshot is not the one saved last")
            _expect(st.load("a").generation == 0, "saving changed the generation")
            _expect(none(st.load("b"), 0), "saving for one aggregate changed another")
            ws = writers(s, _N)
            results = _together([lambda w=w, i=i: store(w).save("c", 0, 0, snap(i, i + 1)) for i, w in enumerate(ws)])  # type: ignore[misc]
            winners = [i for i, ok in enumerate(results) if ok]
            _expect(len(winners) == 1, "%d writers saved at position 0 at the same time: %d were accepted (exactly one must be)" % (_N, len(winners)))
            w = winners[0]
            _expect(plain(st.load("c").snapshot) == plain(snap(w, w + 1)), "the stored snapshot is not the accepted writer's model with its position")

        def rm_durable(s: StoreSet, ms: List[Any] = ms, plain: Any = plain, snap: Any = snap, store: Any = store) -> None:
            if s.reopen is None:
                raise _Skip("the subject has no `reopen` (nothing to restart)")
            _expect(len(ms) > 0, "the traces hold no read model to store")
            store(s).save("a", 0, 0, snap(0, 4))
            again = store(s.reopen())
            _expect(plain(again.load("a").snapshot) == plain(snap(0, 4)), "after reopening, the snapshot is not the one saved")
            _expect(bool(again.save("a", 0, 4, snap(1, 5))), "after reopening, a save at the stored position was refused")

        def rm_discard(s: StoreSet, ms: List[Any] = ms, plain: Any = plain, snap: Any = snap, store: Any = store) -> None:
            st = store(s)
            if getattr(st, "discard", None) is None:
                raise _Skip("the store has no `discard` (its read models cannot be rebuilt)")
            _expect(len(ms) > 0, "the traces hold no read model to store")
            st.discard("a")
            _expect(st.load("a").snapshot is None, "discarding nothing stored something")
            g = st.load("a").generation
            st.save("a", g, 0, snap(0, 7))
            st.save("b", 0, 0, snap(1, 2))
            st.discard("a")
            after = st.load("a")
            _expect(after.snapshot is None, "after discard a snapshot is still stored")
            _expect(plain(st.load("b").snapshot) == plain(snap(1, 2)), "discarding one aggregate changed another")
            _expect(not st.save("a", after.generation, 7, snap(1, 8)), "after discard a save at the old position was accepted")
            _expect(bool(st.save("a", after.generation, 0, snap(1, 1))), "after discard a save at position 0 (in the generation read after it) was refused")

        def rm_generation(s: StoreSet, ms: List[Any] = ms, plain: Any = plain, snap: Any = snap, store: Any = store, none: Any = none) -> None:
            _expect(len(ms) > 0, "the traces hold no read model to store")
            st = store(s)
            _expect(none(st.load("a"), 0), "an unknown aggregate loads as %r (generation 0 and no snapshot are expected)" % (st.load("a"),))
            _expect(not st.save("a", 1, 0, snap(0, 3)), "a save expecting generation 1 on a read model in generation 0 was accepted")
            _expect(bool(st.save("a", 0, 0, snap(0, 3))), "a save in generation 0 at position 0 on an empty store was refused")
            if getattr(st, "discard", None) is None:
                raise _Skip("the store has no `discard` (it is always in generation 0)")
            # what a process read before a rebuild
            held = st.load("a")
            st.discard("a")
            _expect(none(st.load("a"), 1), "after one discard the store answers %r (generation 1 and no snapshot are expected)" % (st.load("a"),))
            # the rebuild leaves the read model at the position it had
            _expect(bool(st.save("a", 1, 0, snap(1, 3))), "a save in the generation read after the discard was refused")
            _expect(
                not st.save("a", held.generation, _position(held), snap(0, 4)),
                "a save from a snapshot read before the discard was accepted (its position fits; the generation must be compared too)",
            )
            _expect(plain(st.load("a").snapshot) == plain(snap(1, 3)), "a save refused for its generation changed the stored snapshot")
            _expect(bool(st.save("a", 1, 3, snap(0, 4))), "a save at the stored generation and position was refused")
            _expect(st.load("a").generation == 1, "saving changed the generation")
            st.discard("a")
            st.discard("a")
            _expect(none(st.load("a"), 3), "after three discards the store answers %r (generation 3 and no snapshot are expected)" % (st.load("a"),))
            st.discard("d")
            _expect(none(st.load("d"), 1), "discarding an aggregate nothing was stored for did not start a generation")
            _expect(st.load("b").generation == 0, "discarding one aggregate changed the generation of another")
            for old in (0, 1, 2):
                _expect(not st.save("a", old, 0, snap(0, 1)), "in generation 3 a save expecting generation %d was accepted" % old)
            if s.reopen is not None:
                again = store(s.reopen())
                _expect(none(again.load("a"), 3), "after reopening, the generation is not the one stored")
                _expect(not again.save("a", 2, 0, snap(0, 1)), "after reopening, a save from an earlier generation was accepted")
                _expect(bool(again.save("a", 3, 0, snap(0, 1))), "after reopening, a save in the stored generation was refused")

        run("readModelStore.%s.conditionalSave" % name, "read model store: a save happens only at the expected position; the model and its position are stored together", conditional_save)
        run("readModelStore.%s.durable" % name, "read model store: a saved snapshot is found again", rm_durable)
        run("readModelStore.%s.discard" % name, "read model store: discard removes the read model of one aggregate, whatever it is (to rebuild it)", rm_discard)
        run(
            "readModelStore.%s.generation" % name,
            "read model store: a save is accepted only in the generation read; discard starts a new generation, and the generation never goes back",
            rm_generation,
        )
    if READ_MODELS:
        checks.append(
            Check(
                "readModelStore.damageDetected",
                "read model store: a damaged read model (a torn save) is detected and rebuilt",
                "skipped",
                "cannot be checked from outside the store: only the adapter knows how its storage is damaged",
            )
        )

    def checkpoint_round_trip(s: StoreSet) -> None:
        cs = s.checkpoints
        if cs is None:
            raise _Skip("the subject has no `checkpoints`")
        _expect(cs.load("x") == 0, "an unknown name does not load as 0")
        cs.save("x", 5)
        _expect(cs.load("x") == 5, "the checkpoint loaded is not the one saved")
        cs.save("x", 7)
        _expect(cs.load("x") == 7 and cs.load("y") == 0, "checkpoints are not kept per name")
        if s.reopen is not None:
            again = s.reopen().checkpoints
            _expect(again is not None and again.load("x") == 7, "after reopening, the checkpoint is lost")

    run("checkpointStore.roundTrip", "checkpoint store: a saved checkpoint is found again, per name", checkpoint_round_trip)


class _Without:
    """A store that offers only load and append (no command ids, no changes)."""

    def __init__(self, inner: Any) -> None:
        self._inner = inner

    def load(self, aggregate_id: str) -> Any:
        return self._inner.load(aggregate_id)

    def append(self, aggregate_id: str, expected_version: int, evs: Sequence[Any]) -> Any:
        return self._inner.append(aggregate_id, expected_version, evs)


class _Guarded:
    def __init__(self, inner: Any, blocked: List[bool]) -> None:
        self._inner, self._blocked = inner, blocked

    def load(self, aggregate_id: str) -> Any:
        return self._inner.load(aggregate_id)

    def save(self, aggregate_id: str, expected_generation: int, expected_position: int, snapshot: Any) -> bool:
        if self._blocked[0] and aggregate_id == "b":
            raise RuntimeError("read model store is down for b")
        return bool(self._inner.save(aggregate_id, expected_generation, expected_position, snapshot))


def check_event_schema_fingerprints(subject: Subject = in_memory) -> Check:
    """Only the check of the event schema fingerprints (ADR-0062; also part of
    `check_adapters`), without the traces."""
    checks: List[Check] = []
    _fingerprint_check(subject, checks)
    return checks[0]


def _fingerprint_check(subject: Subject, checks: List[Check]) -> None:
    """ADR-0062 (optional): the event schema fingerprints of the storage. Starts
    from the layer's own (which the storage may have recorded when opened)."""
    ident = "eventSchemas.fingerprints"
    requirement = "event schemas: the storage records the fingerprints of the event schemas and refuses a layer whose schemas differ (optional; ADR-0062)"
    s: Optional[StoreSet] = None
    try:
        s = _open(subject)
        check = s.check_event_schemas
        if check is None:
            checks.append(Check(ident, requirement, "skipped", "the subject has no `check_event_schemas` (optional)"))
        else:
            own = list(EVENT_SCHEMA_FINGERPRINTS)
            later = EventSchemaFingerprint(len(own) + 1, "Later", "1" * 64)

            def accepts(fs: Sequence[EventSchemaFingerprint], what: str) -> None:
                try:
                    check(fs)
                except Exception as ex:  # noqa: BLE001 - a refusal is what is reported
                    raise _Mismatch("%s: refused (%r)" % (what, ex))

            def refuses(fs: Sequence[EventSchemaFingerprint], what: str, on: Callable[[Sequence[EventSchemaFingerprint]], None]) -> None:
                try:
                    on(fs)
                except Exception:  # noqa: BLE001 - any refusal will do
                    return
                raise _Mismatch(what)

            accepts(own, "the layer's own event schemas")
            accepts(own, "the layer's own event schemas, again")
            if own:
                refuses([own[0]._replace(sha256="2" * 64)] + own[1:], "version 1 with another fingerprint was accepted", check)
                accepts(own, "the layer's own event schemas after a refused fingerprint (was it recorded?)")
            accepts(own + [later], "a later version (a layer of a later schema)")
            refuses(own, "a storage with a version the layer does not know recorded was accepted", check)
            refuses(own + [later._replace(sha256="3" * 64)], "the later version with another fingerprint was accepted", check)
            if s.reopen is not None:
                # the storage may refuse the reopening itself (the generated
                # SQLite stores check the layer's own fingerprints when opened):
                # it kept them
                try:
                    reopened: Optional[StoreSet] = s.reopen()
                except Exception:  # noqa: BLE001 - a refusal when opening
                    reopened = None
                if reopened is not None:
                    if reopened.check_event_schemas is not None:
                        refuses(own, "after reopening, the recorded fingerprints are lost", reopened.check_event_schemas)
                    if reopened.close is not None:
                        reopened.close()
            checks.append(Check(ident, requirement, "passed", ""))
    except _Mismatch as ex:
        checks.append(Check(ident, requirement, "failed", str(ex)))
    except Exception as ex:  # noqa: BLE001 - an adapter that raises fails the check
        checks.append(Check(ident, requirement, "failed", "raised: " + repr(ex)))
    try:
        if s is not None and s.close is not None:
            s.close()
    except Exception:  # noqa: BLE001 - closing is not what is checked
        pass


def check_legacy_event_schema(subject: Subject = in_memory) -> Check:
    """Only the check of the event schema of the events stored without one
    (ADR-0065; also part of `check_adapters`), without the traces."""
    checks: List[Check] = []
    _legacy_check(subject, checks)
    return checks[0]


def _legacy_check(subject: Subject, checks: List[Check]) -> None:
    """ADR-0065 (optional): the event schema of the events stored without one.
    On a new storage with the layer's own fingerprints: 1 when the layer knows
    schema 1 only, else 0 (no such events), and None for a domain declaring no
    event schemas; the same schema declared is accepted; another one is
    refused, changing nothing; reopened, the storage still has it."""
    ident = "eventSchemas.legacy"
    requirement = "event schemas: the storage records the event schema of the events stored without one and refuses another one declared (optional; ADR-0065)"
    s: Optional[StoreSet] = None
    try:
        s = _open(subject)
        decide = s.legacy_event_schema
        if decide is None:
            checks.append(Check(ident, requirement, "skipped", "the subject has no `legacy_event_schema` (optional)"))
        else:
            own = list(EVENT_SCHEMA_FINGERPRINTS)
            first = decide(own, None)
            if not own:
                _expect(first is None, "a domain declaring no event schemas got the schema %r for the events stored without one" % (first,))
            else:
                want = 1 if len(own) == 1 else 0
                _expect(first == want, "a new storage: the schema of the events stored without one is %r, want %d" % (first, want))
                _expect(decide(own, None if want == 0 else want) == want, "the schema recorded, declared again, is not accepted as it is")
                try:
                    decide(own, 2 if want == 1 else 1)
                    refused = False
                except Exception:  # noqa: BLE001 - any refusal will do
                    refused = True
                _expect(refused, "a declaration other than the schema recorded was accepted")
                _expect(decide(own, None) == want, "after a refused declaration, the schema recorded changed")
                if s.reopen is not None:
                    again = s.reopen()
                    if again.legacy_event_schema is not None:
                        _expect(again.legacy_event_schema(own, None) == want, "after reopening, the schema recorded is lost")
                    if again.close is not None:
                        again.close()
            checks.append(Check(ident, requirement, "passed", ""))
    except _Mismatch as ex:
        checks.append(Check(ident, requirement, "failed", str(ex)))
    except Exception as ex:  # noqa: BLE001 - an adapter that raises fails the check
        checks.append(Check(ident, requirement, "failed", "raised: " + repr(ex)))
    try:
        if s is not None and s.close is not None:
            s.close()
    except Exception:  # noqa: BLE001 - closing is not what is checked
        pass


def _layer_checks(fx: Any, subject: Subject, checks: List[Check]) -> None:
    """The generated layers on the stores under test, where a trace cannot go:
    a store without command ids, and a dispatcher whose read model store fails."""
    first = next((st for t in fx["traces"] for st in t["steps"] if st["op"] == "command" and st["outcome"] == "accepted"), None)

    def request(a: str) -> Dict[str, Any]:
        r = dict(first["request"]) if first is not None else {}
        r[fx["idField"]] = a
        return r

    def attempt(ident: str, requirement: str, body: Callable[[StoreSet], List[str]]) -> None:
        try:
            if first is None:
                raise _Mismatch("the traces accept no command")
            s = _open(subject)
            problems = body(s)
            if s.close is not None:
                s.close()
            checks.append(Check(ident, requirement, "passed" if not problems else "failed", "; ".join(problems)))
        except _Skip as ex:
            checks.append(Check(ident, requirement, "skipped", str(ex)))
        except _Mismatch as ex:
            checks.append(Check(ident, requirement, "failed", str(ex)))
        except Exception as ex:  # noqa: BLE001
            checks.append(Check(ident, requirement, "failed", "raised: " + repr(ex)))

    def needs_support(s: StoreSet) -> List[str]:
        assert first is not None
        real = s.events
        controller = _controller(_Without(real), s.read_models, "sync")
        refused = False
        try:
            controller.dispatch(first["useCase"], dict(request("a"), **{fx["commandIdField"]: "k"}))
        except Exception:  # noqa: BLE001 - the refusal
            refused = True
        plain = controller.dispatch(first["useCase"], request("a"))
        problems = []
        if not refused:
            problems.append("a request with a command id ran on a store without find_command")
        if plain["status"] != "accepted" or real.load("a").version == 0:
            problems.append("a request without a command id returned " + _show(plain))
        return problems

    def dispatcher(s: StoreSet) -> List[str]:
        assert first is not None
        real, stores = s.events, s.read_models
        if getattr(real, "changes_since", None) is None:
            raise _Skip("the store has no `changes_since`")
        blocked = [False]
        guarded = _stores({attribute: _Guarded(getattr(stores, attribute), blocked) for _, attribute in READ_MODELS})
        checkpoints = s.checkpoints if s.checkpoints is not None else _in_memory_checkpoints()
        controller = _controller(real, stores, "deferred")
        d = _dispatcher(real, guarded, checkpoints)

        def position(a: str) -> int:
            return min(_position(getattr(stores, attribute).load(a)) for _, attribute in READ_MODELS)

        problems = []
        for a in ("a", "b"):
            vm = controller.dispatch(first["useCase"], request(a))
            if vm["status"] != "accepted" or vm.get("readModelsCurrent") is not False:
                problems.append("deferred command on " + a + ": " + _show(vm))
        len_a = real.load("a").version
        len_b = real.load("b").version
        seq = [c.sequence for c in real.changes_since(0)]
        if len(seq) != 2:
            return problems + ["two appends are listed as %r" % (seq,)]
        if position("a") != 0 or position("b") != 0:
            problems.append("a deferred command updated a read model")
        blocked[0] = True
        r1 = d.run_once()
        if (r1.changes, r1.checkpoint, r1.current) != (2, seq[0], False):
            problems.append("round with b blocked: " + repr(r1))
        if position("a") != len_a or position("b") != 0:
            problems.append("after the blocked round: a must be current, b untouched")
        if checkpoints.load("read-models") != seq[0]:
            problems.append("the checkpoint moved past a change that was not applied")
        blocked[0] = False
        r2 = d.run_once()
        if (r2.changes, r2.checkpoint, r2.current) != (1, seq[1], True):
            problems.append("round after b recovered: " + repr(r2))
        if position("b") != len_b:
            problems.append("b was not brought up to date")
        r3 = d.run_once()
        if (r3.changes, r3.checkpoint, r3.current) != (0, seq[1], True):
            problems.append("idle round: " + repr(r3))
        try:
            _dispatcher(_Without(real), stores, _in_memory_checkpoints()).run_once()
            problems.append("a store without changes_since was accepted")
        except Exception:  # noqa: BLE001 - the refusal
            pass
        return problems

    def rebuild(s: StoreSet) -> List[str]:
        assert first is not None
        real, stores = s.events, s.read_models
        if getattr(real, "changes_since", None) is None:
            raise _Skip("the store has no `changes_since`")
        if any(getattr(_store_of(stores, name), "discard", None) is None for name, _ in READ_MODELS):
            raise _Skip("a read model store has no `discard`")
        controller = _controller(real, stores, "sync")
        projector = _projector(real, stores)
        problems = []

        def plain_of(a: str) -> List[Any]:
            out = []
            for name, _ in READ_MODELS:
                snapshot = _store_of(stores, name).load(a).snapshot
                out.append(None if snapshot is None else {"position": snapshot.position, "model": to_plain(MODEL_DESCS[name], snapshot.model)})
            return out

        for a in ("a", "b"):
            controller.dispatch(first["useCase"], request(a))
        sound = {"a": plain_of("a"), "b": plain_of("b")}
        # damage: another model, at the position of the end of the stream (catching
        # up finds nothing to do), in the generation the read model is in
        others = _samples(fx)[1]
        for a in ("a", "b"):
            version = real.load(a).version
            for name, _ in READ_MODELS:
                store = _store_of(stores, name)
                current = store.load(a)
                stored = current.snapshot
                if stored is None:
                    raise _Mismatch("no read model %s after a command" % name)
                now = to_plain(MODEL_DESCS[name], stored.model)
                wrong = next((m for m in others[name] if to_plain(MODEL_DESCS[name], m) != now), None)
                if wrong is None:
                    store.save(a, current.generation, stored.position, read_model_ports.ReadModelSnapshot(stored.model, version + 2))
                else:
                    store.save(a, current.generation, stored.position, read_model_ports.ReadModelSnapshot(wrong, version))
        # what a process holds that read the damaged read models of a
        held = [_store_of(stores, name).load("a") for name, _ in READ_MODELS]
        if not projector.project("a", -1, ()):
            problems.append("catching up reported a damaged read model as not current")
        if plain_of("a") == sound["a"]:
            problems.append("the damage was not stored (nothing to rebuild)")
        one = projector.rebuild("a")
        if not one or plain_of("a") != sound["a"]:
            problems.append("after rebuilding a: %s, the projection is %s" % (_show(plain_of("a")), _show(sound["a"])))
        # ADR-0059: that process saves what it holds; nothing of it may be stored
        for (name, _), h in zip(READ_MODELS, held):
            if h.snapshot is None:
                continue
            again = read_model_ports.ReadModelSnapshot(h.snapshot.model, h.snapshot.position + 1)
            if _store_of(stores, name).save("a", h.generation, h.snapshot.position, again):
                problems.append("after rebuilding a, a save from a snapshot of %s read before the rebuild was accepted" % name)
        if plain_of("a") != sound["a"]:
            problems.append("after rebuilding a, a save from before the rebuild changed the read models")
        if plain_of("b") == sound["b"]:
            problems.append("rebuilding a changed b")
        everything = projector.rebuild_all()
        if tuple(everything) != (2, True):
            problems.append("rebuild_all returned %r" % (everything,))
        if plain_of("a") != sound["a"] or plain_of("b") != sound["b"]:
            problems.append("after rebuild_all the read models are not the projections")
        try:
            _projector(real, _stores({attribute: _Guarded(getattr(stores, attribute), [False]) for _, attribute in READ_MODELS})).rebuild("a")
            problems.append("a read model store without discard was accepted")
        except Exception:  # noqa: BLE001 - the refusal
            pass
        return problems

    attempt("layers.commandIdNeedsSupport", "a use case given a command id refuses a store that cannot record command ids", needs_support)
    if READ_MODELS:
        attempt("layers.dispatcher", "a dispatcher brings the read models up to date and does not move its checkpoint past an aggregate it could not catch up", dispatcher)
        attempt(
            "layers.rebuild",
            "rebuilding gives back the projection of the stream, whatever was stored, and what was read before it is not saved after it",
            rebuild,
        )


def check_adapters(fixtures: Any, subject: Subject = in_memory) -> Report:
    """Checks the stores a `subject` makes against the runtime model: replays
    the traces of `domainc testgen --runtime` (the parsed
    `<stem>.runtime.fixtures.json`) on the generated layers over those stores,
    then checks the requirements on adapters one by one. This is a test, not a
    proof: the traces are samples, and what happens when a process stops in the
    middle of a write cannot be seen from here."""
    fx = fixtures
    if not isinstance(fx, dict) or fx.get("kind") != "runtime" or not isinstance(fx.get("traces"), list):
        raise ValueError("check_adapters: the fixtures are not runtime traces (domainc testgen --runtime)")
    if fx.get("entry") != ENTRY:
        raise ValueError("check_adapters: the traces are of %s, this layout is of %s" % (fx.get("entry"), ENTRY))
    if sorted(fx.get("readModels", [])) != sorted(name for name, _ in READ_MODELS):
        raise ValueError("check_adapters: the traces and this layout have different read models (generate both again)")
    tally = _Tally()
    checks: List[Check] = []
    probe = _open(subject)
    missing = []
    if getattr(probe.events, "find_command", None) is None:
        missing.append("find_command")
    if READ_MODELS and getattr(probe.events, "changes_since", None) is None:
        missing.append("changes_since")
    no_discard = probe.read_models is not None and any(getattr(_store_of(probe.read_models, name), "discard", None) is None for name, _ in READ_MODELS)
    if probe.close is not None:
        probe.close()
    requirement = "the generated layers over these stores do what the runtime model does, step by step"
    if missing or no_discard:
        what = (["%s of the event store" % " and ".join(missing)] if missing else []) + (["discard of the read model stores"] if no_discard else [])
        checks.append(Check("traces", requirement, "failed", "not run: the traces need %s" % " and ".join(what)))
    else:
        _replay(fx, subject, tally)
        checks.append(Check("traces", requirement, "passed" if tally.failures == 0 else "failed", "" if tally.failures == 0 else "%d differences" % tally.failures))
    _direct_checks(fx, subject, checks)
    _layer_checks(fx, subject, checks)
    _fingerprint_check(subject, checks)
    _legacy_check(subject, checks)
    for c in checks:
        if c.status == "failed" and c.id != "traces":
            tally.note(c.id + ": " + c.detail)
    return Report(
        ok=all(c.status != "failed" for c in checks),
        traces=len(fx["traces"]),
        steps=tally.steps,
        failures=tally.failures,
        outcomes=tally.outcomes,
        checks=tuple(checks),
        messages=tuple(tally.messages),
    )
