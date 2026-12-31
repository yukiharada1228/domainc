"""A stress test of the generated Python layers that drive a saga over SQLite
(ADR-0067 stage 7): the twin of saga_stress.mjs (same files, operations,
checks and output). A random check, neither a proof nor exhaustive.

usage: saga_stress.py <parent dir of the packages> <saga package> <participant package> <fixtures.json> <seed> [workers=4] [ops=80]
(internal) saga_stress.py worker <parent> <saga package> <participant package> <fixtures> <work dir> <seed> <ops> <kill budget>
"""
import importlib
import json
import os
import random as random_module
import re
import signal
import sqlite3
import subprocess
import sys
import tempfile
import threading

SAGAS = ("s0", "s1", "s2", "s3")
FEEDS = ("parts", "timer")


def show(v):
    return json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def is_busy(e):
    return re.search(r"SQLITE_BUSY|database is locked", str(e), re.IGNORECASE) is not None


def fnv(s):
    h = 2166136261
    for ch in s:
        h = ((h ^ ord(ch)) * 16777619) & 0xFFFFFFFF
    return h


class Layers:
    def __init__(self, parent, package, part):
        sys.path.insert(0, parent)
        self.main = importlib.import_module(package + ".main")
        self.runner = importlib.import_module(package + ".application.saga_runner")
        self.ports = importlib.import_module(package + ".application.ports.saga_store")
        domain_dir = os.path.join(parent, package, "domain")
        stem = next(f[:-3] for f in os.listdir(domain_dir) if f.endswith(".py") and f != "__init__.py")
        self.domain = importlib.import_module(package + ".domain." + stem)
        self.plain = importlib.import_module(package + ".adapters.plain_json")
        self.schema = importlib.import_module(package + ".adapters.schema")
        self.saga_sqlite = importlib.import_module(package + ".adapters.gateways.sqlite")
        self.part_store = importlib.import_module(part + ".adapters.gateways.sqlite_event_store")
        self.part_sqlite = importlib.import_module(part + ".adapters.gateways.sqlite")


class Stores:
    def __init__(self, L, work):
        self.connections = []
        c = L.saga_sqlite.connect(os.path.join(work, "saga.db"))
        self.connections.append(c)
        self.saga = L.main.sqlite_saga_stores(c)

        def event_store(name):
            conn = L.part_sqlite.connect(os.path.join(work, name))
            self.connections.append(conn)
            return L.part_store.SqliteEventStore(conn, lambda e: e, lambda j: j)

        self.feeds = {f: event_store(f + ".db") for f in FEEDS}
        self.participant = event_store("participant.db")

    def close(self):
        for c in self.connections:
            c.close()


def fact_pool(fixtures):
    facts = {}
    for tr in fixtures["traces"]:
        for st in tr["steps"]:
            if st["op"] == "fact":
                facts[show(st["input"])] = st["input"]
    return list(facts.values())


def to_input(fixtures, event):
    if isinstance(event, dict) and "fact" in event:
        return event["fact"]
    if isinstance(event, dict) and "fired" in event:
        return fixtures["timerInput"]
    return None


class Gateway:
    """The participant: applies a command at most once by its id, or records its refusal."""

    def __init__(self, L, participant, retry, on_recorded):
        self.L = L
        self.participant = participant
        self.retry = retry
        self.on_recorded = on_recorded

    def send(self, saga_id, command, command_id):
        if self.retry():
            return "retry"
        agg = "p-" + saga_id
        refuse = fnv(command_id) % 4 == 0
        for _ in range(100):
            version = self.participant.load(agg).version
            if refuse:
                r = self.participant.refuse(agg, version, command_id)
            else:
                r = self.participant.append(agg, version, [{"command": self.L.plain.to_plain(self.L.schema.COMMAND, command)}], command_id)
            kind = type(r).__name__
            if kind == "VersionConflict":
                continue
            if kind == "Appended":
                answer = "refused" if refuse else "accepted"
            elif kind == "Duplicate":
                answer = "accepted"
            else:
                answer = "refused"
            self.on_recorded()
            return answer
        return "retry"


def worker(argv):
    parent, package, part, fixtures_path, work, seed, ops, kill_budget = argv
    L = Layers(parent, package, part)
    with open(fixtures_path, encoding="utf-8") as f:
        fixtures = json.load(f)
    facts = fact_pool(fixtures)
    rnd = random_module.Random(int(seed))
    kill = int(kill_budget) > 0
    counts = {}

    def bump(k):
        counts[k] = counts.get(k, 0) + 1

    S = Stores(L, work)

    def die():
        os.kill(os.getpid(), signal.SIGKILL)

    def on_recorded():
        if kill and rnd.random() < 0.03:
            die()

    gateway = Gateway(L, S.participant, lambda: rnd.random() < 0.08, on_recorded)
    runner = L.main.create_saga_runner(gateway, S.saga.store, S.saga.checkpoints)

    def translate(event, change):
        if kill and rnd.random() < 0.005:
            die()
        p = to_input(fixtures, event)
        return None if p is None else L.plain.from_plain(L.schema.INPUT, p)

    for _ in range(int(ops)):
        r = rnd.random()
        saga_id = rnd.choice(SAGAS)
        try:
            if r < 0.15:
                runner.record_fact(saga_id, "f%d" % rnd.randrange(20), L.plain.from_plain(L.schema.INPUT, rnd.choice(facts)))
                bump("fact")
            elif r < 0.55:
                runner.run_once(saga_id)
                bump("run")
            elif r < 0.7:
                feed = rnd.choice(FEEDS)
                runner.deliver(feed, S.feeds[feed], translate)
                bump("deliver")
            elif r < 0.9:
                feed = rnd.choice(FEEDS)
                agg = ("t%d" % rnd.randrange(2)) if feed == "timer" else ("a%d" % rnd.randrange(3))
                events = []
                for _ in range(1 + rnd.randrange(2)):
                    if rnd.random() < 1 / 7:
                        events.append({"other": None})
                    elif feed == "timer":
                        events.append({"fired": {"deadline": agg}})
                    else:
                        events.append({"fact": rnd.choice(facts)})
                for _ in range(100):
                    version = S.feeds[feed].load(agg).version
                    if type(S.feeds[feed].append(agg, version, events, None, saga_id)).__name__ == "Appended":
                        break
                bump("emit")
            else:
                S.saga.checkpoints.save("saga-feed:" + rnd.choice(FEEDS), 0)
                bump("lose")
        except Exception as e:  # noqa: BLE001 - busy is a retry; anything else is a problem
            if is_busy(e):
                bump("busy")
                continue
            import traceback

            with open(os.path.join(work, "problem-%s.txt" % seed), "w", encoding="utf-8") as f:
                f.write("%s: %s\n%s" % (type(e).__name__, e, traceback.format_exc()))
            S.close()
            os._exit(3)
    S.close()
    with open(os.path.join(work, "counts-%s.json" % seed), "w", encoding="utf-8") as f:
        json.dump(counts, f)
    os._exit(0)


def settle_and_check(L, fixtures, work, counts):
    S = Stores(L, work)
    problems = []
    gateway = Gateway(L, S.participant, lambda: False, lambda: None)
    runner = L.main.create_saga_runner(gateway, S.saga.store, S.saga.checkpoints)

    def translate(event, change):
        p = to_input(fixtures, event)
        return None if p is None else L.plain.from_plain(L.schema.INPUT, p)

    for round_ in range(52):
        if round_ > 50:
            problems.append("did not settle in 50 rounds")
            break
        done = 0
        for f in FEEDS:
            done += runner.deliver(f, S.feeds[f], translate).recorded
        for s in SAGAS:
            done += runner.run_once(s).sent
        if done == 0:
            break

    def plain_cmd(c):
        return show(L.plain.to_plain(L.schema.COMMAND, c))

    pdb = sqlite3.connect(os.path.join(work, "participant.db"))
    applied = {r[0] for r in pdb.execute("SELECT command_id FROM domainc_appends WHERE command_id IS NOT NULL")}
    refused = {r[0] for r in pdb.execute("SELECT command_id FROM domainc_refusals")}
    for cid, n in pdb.execute("SELECT command_id, COUNT(*) AS n FROM domainc_appends WHERE command_id IS NOT NULL GROUP BY aggregate_id, command_id HAVING n > 1"):
        problems.append("the participant applied %s %d times" % (cid, n))
    for cid in applied & refused:
        problems.append("the participant applied and refused %s" % cid)
    pdb.close()
    from_feeds = {s: [] for s in SAGAS}
    for f in FEEDS:
        for ch in S.feeds[f].saga_changes_since(0):
            for i, ev in enumerate(ch.events):
                if to_input(fixtures, ev) is not None and ch.saga_id in from_feeds:
                    from_feeds[ch.saga_id].append("fact:" + L.runner.event_id(f, ch.aggregate_id, ch.version + i + 1))
    for s in SAGAS:
        stream = S.saga.store.load(s)
        ids = [x.id for x in stream.inputs]
        if len(set(ids)) != len(ids):
            problems.append("%s: an input id is recorded twice" % s)
        for k, x in enumerate(stream.inputs):
            if not x.id.startswith("reply:"):
                continue
            before = L.runner.view(L.ports.SagaStream(tuple(stream.inputs[:k]), k))
            j, n = (int(v) for v in x.id[6:].split("/"))
            c = next((p for p in before.pending if p.input == j and p.index == n), None)
            if c is None:
                problems.append("%s: result %s at %d answers no pending command" % (s, x.id, k))
                continue
            rt = L.domain.reply_to(x.input)
            if rt is None or plain_cmd(rt.value[0]) != plain_cmd(c.command):
                problems.append("%s: result %s is not the result of its command" % (s, x.id))
            cid = L.runner.command_id(s, c)
            ok = rt is not None and rt.value[1]
            if (cid not in applied) if ok else (cid not in refused):
                problems.append("%s: %s records %s; the participant did not (%s)" % (s, x.id, "accepted" if ok else "refused", cid))
        state = L.domain.initial
        for x in stream.inputs:
            state = L.domain.react(state, x.input)[0]
        v = L.runner.view(stream)
        if show(L.plain.to_plain(L.schema.STATE, state)) != show(L.plain.to_plain(L.schema.STATE, v.state)):
            problems.append("%s: the view is not the fold of react" % s)
        if v.pending:
            problems.append("%s: %d commands pending once settled" % (s, len(v.pending)))
        want = from_feeds[s]
        for fid in set(want):
            n = ids.count(fid)
            if n != 1:
                problems.append("%s: the feed event %s is recorded %d times" % (s, fid, n))
        for fid in ids:
            if re.match(r"^fact:(parts|timer)/", fid) and fid not in want:
                problems.append("%s: %s is not an event of a feed" % (s, fid))
        issued = {plain_cmd(c.command) for c in v.issued}
        if v.terminal and not v.completed:
            for x in stream.inputs:
                rt = L.domain.reply_to(x.input)
                if rt is None or not rt.value[1]:
                    continue
                k = L.domain.compensation(rt.value[0])
                if k is not None and plain_cmd(k.value) not in issued:
                    problems.append("%s: given up without the compensation %s" % (s, plain_cmd(k.value)))
        parsed = [json.loads(c) for c in issued]
        timer_used = any(isinstance(c, dict) and c.get("kind") == "timer" for c in parsed)
        timer_cancel = any(isinstance(c, dict) and c.get("kind") == "timer" and isinstance(c.get("c"), dict) and c["c"].get("kind") == "cancel" for c in parsed)
        if v.terminal and timer_used and not timer_cancel:
            problems.append("%s: decided without cancelling its deadline" % s)
        st = ("completed" if v.completed else "given up") if v.terminal else "open"
        counts["saga." + st] = counts.get("saga." + st, 0) + 1
        counts["inputs"] = counts.get("inputs", 0) + len(stream.inputs)
    S.close()
    return problems


def main(argv):
    parent, package, part, fixtures_path, seed = argv[:5]
    workers = int(argv[5]) if len(argv) > 5 else 4
    ops = argv[6] if len(argv) > 6 else "80"
    work = tempfile.mkdtemp(prefix="saga-stress-")
    problems = []
    totals = {"kills": 0, "workers": 0}
    lock = threading.Lock()

    def slot(w):
        for gen in range(3):
            s = str(int(seed) * 1000 + w * 10 + gen)
            p = subprocess.run(
                [sys.executable, "-I", os.path.abspath(__file__), "worker", parent, package, part, fixtures_path, work, s, ops, str(2 - gen)],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
            )
            with lock:
                totals["workers"] += 1
            if p.returncode == -signal.SIGKILL:
                with lock:
                    totals["kills"] += 1
                continue
            if p.returncode != 0:
                why = "exit %d" % p.returncode
                try:
                    with open(os.path.join(work, "problem-%s.txt" % s), encoding="utf-8") as f:
                        why = f.read()
                except OSError:
                    pass
                with lock:
                    problems.append("worker %s: %s" % (s, " | ".join(why.splitlines()[:3])))
            return

    threads = [threading.Thread(target=slot, args=(w,)) for w in range(workers)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    counts = dict(totals)
    for f in os.listdir(work):
        if f.startswith("counts-"):
            with open(os.path.join(work, f), encoding="utf-8") as fh:
                for k, n in json.load(fh).items():
                    counts[k] = counts.get(k, 0) + n
    if not problems:
        L = Layers(parent, package, part)
        with open(fixtures_path, encoding="utf-8") as f:
            fixtures = json.load(f)
        problems.extend(settle_and_check(L, fixtures, work, counts))
    print(json.dumps({"ok": not problems, "problems": problems[:10], "counts": counts}, separators=(",", ":")))
    return 0 if not problems else 1


if __name__ == "__main__":
    if sys.argv[1] == "worker":
        worker(sys.argv[2:])
    else:
        sys.exit(main(sys.argv[1:]))
