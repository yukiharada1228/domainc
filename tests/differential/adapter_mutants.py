"""Adapters that break one requirement each (ADR-0056): the conformance kit
must fail the check of that requirement. Every mutant wraps the layout's
in-memory stores and changes one thing. `sound*` subjects break nothing.

subjects(kit, mod) -> {name: subject}
"""
import dataclasses
import threading
import time


def subjects(kit, mod):
    ports = mod("application.ports.event_store")
    try:
        rm_ports = mod("application.ports.read_model_store")
    except Exception:  # noqa: BLE001 - a layout without read models
        rm_ports = None

    class Events:
        """Passes everything through; mutants override one method."""

        def __init__(self, inner):
            self.inner = inner

        def load(self, a):
            return self.inner.load(a)

        def append(self, a, v, e, c=None):
            return self.inner.append(a, v, e, c)

        def find_command(self, a, c):
            return self.inner.find_command(a, c)

        def changes_since(self, s):
            return self.inner.changes_since(s)

    class TornCommandId(Events):
        """A refused append still records its command id."""

        def __init__(self, inner):
            super().__init__(inner)
            self.torn = {}

        def append(self, a, v, e, c=None):
            if c is not None and (a, c) in self.torn:
                return ports.Duplicate(self.torn[(a, c)])
            r = self.inner.append(a, v, e, c)
            if isinstance(r, ports.VersionConflict) and c is not None:
                self.torn[(a, c)] = ()
            return r

        def find_command(self, a, c):
            return self.torn.get((a, c), self.inner.find_command(a, c))

    class TornAppend(Events):
        """A refused append leaves its first event behind."""

        def append(self, a, v, e, c=None):
            r = self.inner.append(a, v, e, c)
            if isinstance(r, ports.VersionConflict):
                self.inner.append(a, r.actual_version, tuple(e)[:1])
            return r

    class RacyAppend(Events):
        """The check and the write are apart."""

        def append(self, a, v, e, c=None):
            seen = self.inner.load(a).version
            time.sleep(0.02)
            if seen != v:
                return ports.VersionConflict(seen)
            return self.inner.append(a, self.inner.load(a).version, e, c)

    class VersionCountsAppends(Events):
        def __init__(self, inner):
            super().__init__(inner)
            self.appends = {}

        def load(self, a):
            return ports.EventStream(self.inner.load(a).events, self.appends.get(a, 0))

        def append(self, a, v, e, c=None):
            if c is not None and self.inner.find_command(a, c) is not None:
                return self.inner.append(a, v, e, c)
            if v != self.appends.get(a, 0):
                return ports.VersionConflict(self.appends.get(a, 0))
            r = self.inner.append(a, self.inner.load(a).version, e, c)
            if not isinstance(r, ports.Appended):
                return r
            self.appends[a] = self.appends.get(a, 0) + 1
            return ports.Appended(self.appends[a])

    class ForgetsCommandIds(Events):
        def append(self, a, v, e, c=None):
            return self.inner.append(a, v, e)

        def find_command(self, a, c):
            return None

    class CommandIdsAcrossAggregates(Events):
        def __init__(self, inner):
            super().__init__(inner)
            self.all = {}

        def append(self, a, v, e, c=None):
            if c is not None and c in self.all:
                return ports.Duplicate(self.all[c])
            r = self.inner.append(a, v, e)
            if isinstance(r, ports.Appended) and c is not None:
                self.all[c] = tuple(e)
            return r

        def find_command(self, a, c):
            return self.all.get(c)

    class ListsRefusedAppends(Events):
        def __init__(self, inner):
            super().__init__(inner)
            self.log = []

        def append(self, a, v, e, c=None):
            r = self.inner.append(a, v, e, c)
            if not isinstance(r, ports.Duplicate):
                self.log.append(a)
            return r

        def changes_since(self, s):
            s = max(0, s)
            return tuple(ports.Change(s + i + 1, a) for i, a in enumerate(self.log[s:]))

    class ChangesNotAfter(Events):
        def changes_since(self, s):
            return self.inner.changes_since(max(0, s - 1))

    class WithoutCommandIds:
        def __init__(self, inner):
            self.inner = inner

        def load(self, a):
            return self.inner.load(a)

        def append(self, a, v, e, c=None):
            return self.inner.append(a, v, e)

        def changes_since(self, s):
            return self.inner.changes_since(s)

    class MapStore:
        """A read model store of its own."""

        def __init__(self, kind):
            self.kind = kind
            self.snapshots = {}
            self.generations = {}
            self.lock = threading.Lock()

        def load(self, a):
            return rm_ports.StoredReadModel(self.generations.get(a, 0), self.snapshots.get(a))

        def _position(self, a):
            s = self.snapshots.get(a)
            return 0 if s is None else s.position

        def save(self, a, generation, expected, snapshot):
            if self.kind == "unconditionalSave":
                self.snapshots[a] = snapshot
                return True
            # the generation read is not compared: what was read before a rebuild is saved after it
            if self.kind != "ignoresGeneration" and self.generations.get(a, 0) != generation:
                return False
            if self.kind == "racySave":
                if self._position(a) != expected:
                    return False
                time.sleep(0.02)
                self.snapshots[a] = snapshot
                return True
            with self.lock:
                if self._position(a) != expected:
                    return False
                if self.kind == "positionApart":
                    snapshot = dataclasses.replace(snapshot, position=expected + 1)
                self.snapshots[a] = snapshot
                return True

        def discard(self, a):
            # a discard that leaves the snapshot: a rebuild then starts from the damage
            had = self.snapshots.get(a) is not None
            if self.kind != "discardKeepsSnapshot":
                self.snapshots.pop(a, None)
            # a discard that starts no generation
            if self.kind == "discardKeepsGeneration":
                return
            # the generation is kept with the snapshot: none without one
            if self.kind == "noGenerationWithoutSnapshot" and not had:
                return
            self.generations[a] = self.generations.get(a, 0) + 1

    class WithoutDiscard:
        def __init__(self, inner):
            self.inner = inner

        def load(self, a):
            return self.inner.load(a)

        def save(self, a, generation, expected, snapshot):
            return self.inner.save(a, generation, expected, snapshot)

    def with_events(make):
        def subject():
            s = kit.in_memory()
            return dataclasses.replace(s, events=make(s.events))

        return subject

    def with_models(kind, discards=True):
        def subject():
            s = kit.in_memory()
            if s.read_models is None:
                return s
            attributes = [f.name for f in dataclasses.fields(s.read_models)]
            stores = {a: MapStore(kind) for a in attributes}
            return dataclasses.replace(s, read_models=type(s.read_models)(**{a: (st if discards else WithoutDiscard(st)) for a, st in stores.items()}))

        return subject

    def sound_reopen():
        s = kit.in_memory()
        s.reopen = lambda: s
        return s

    def forgets_on_reopen():
        s = kit.in_memory()
        s.reopen = kit.in_memory
        return s

    class OneCheckpoint:
        def __init__(self, inner):
            self.inner = inner

        def load(self, name):
            return self.inner.load("x")

        def save(self, name, sequence):
            self.inner.save("x", sequence)

    def one_checkpoint_for_all():
        s = kit.in_memory()
        return s if s.checkpoints is None else dataclasses.replace(s, checkpoints=OneCheckpoint(s.checkpoints))

    return {
        "sound": kit.in_memory,
        "soundReopen": sound_reopen,
        "tornCommandId": with_events(TornCommandId),
        "tornAppend": with_events(TornAppend),
        "racyAppend": with_events(RacyAppend),
        "versionCountsAppends": with_events(VersionCountsAppends),
        "forgetsOnReopen": forgets_on_reopen,
        "forgetsCommandIds": with_events(ForgetsCommandIds),
        "commandIdsAcrossAggregates": with_events(CommandIdsAcrossAggregates),
        "listsRefusedAppends": with_events(ListsRefusedAppends),
        "changesNotAfter": with_events(ChangesNotAfter),
        "unconditionalSave": with_models("unconditionalSave"),
        "racySave": with_models("racySave"),
        "positionApart": with_models("positionApart"),
        "discardKeepsSnapshot": with_models("discardKeepsSnapshot"),
        "withoutDiscard": with_models("sound", discards=False),
        "ignoresGeneration": with_models("ignoresGeneration"),
        "discardKeepsGeneration": with_models("discardKeepsGeneration"),
        "noGenerationWithoutSnapshot": with_models("noGenerationWithoutSnapshot"),
        "oneCheckpointForAll": one_checkpoint_for_all,
        "withoutCommandIds": with_events(WithoutCommandIds),
    }
