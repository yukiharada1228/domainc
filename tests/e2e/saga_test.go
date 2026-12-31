//go:build e2e

package e2e

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/yukiharada1228/domainc/internal/project"
)

// ADR-0067 stage 3b: `generate --arch clean` for a saga (Domain.Fulfillment)
// emits the layers that drive it, in TypeScript (both backends) and Python.
// They compile under strict tsc, obey the dependency rule, and the same
// scenario (facts, rounds of the runner against participants that record
// what they applied or refused, a crash after a participant recorded a
// command, a result arriving after the saga gave up, inputs that are refused)
// gives the same output in every language, equal to the recorded one. The
// manifest records the saga's obligations and the theorems of the model of
// driving a saga, not those of an aggregate's runtime.
//
// Stage 3c: the scenario also delivers participants' appends recorded with a
// saga id (an event read again records nothing; a lost checkpoint reads
// everything again; a translation into a result is refused), and runs with
// the saga store and checkpoints over SQLite as well (TypeScript and Python),
// reopening the file in the middle: the output is the same.
//
// Stage 3d: `testgen --runtime` writes traces of the model of driving a saga
// (`DomainC.Runtime.sexec`, proved to take steps of the model); the same
// layers replay them, two runners over one store, and hold what the model
// holds after every step. Runners that depart from the model are detected.
//
// Stage 4: the traces also append to a participant feed and deliver it (again
// after a lost checkpoint, a crash at an append, or with the other process
// delivering in between), and are replayed over the SQLite saga store and
// checkpoints too, each process with its own connection to one file.
func TestSagaRunner(t *testing.T) {
	root := repoRoot(t)
	data := filepath.Join(root, "tests", "e2e", "testdata", "saga")
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	scenario := filepath.Join(data, "fulfillment.scenario.json")
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	participantLayers(t, root, ws, true)
	checkManifest := func(who, dir string) {
		var m project.Manifest
		mb, err := os.ReadFile(filepath.Join(dir, "domainc-manifest.json"))
		if err != nil {
			t.Fatal(err)
		}
		json.Unmarshal(mb, &m)
		proved := map[string]bool{}
		for _, o := range m.Obligations {
			if o.Status == "proved" {
				proved[o.ID] = true
			}
		}
		for _, id := range []string{"saga.terminates", "saga.compensates", "saga.compensation_accepted.release",
			"runtime.saga.participant_safe", "runtime.saga.command_once", "runtime.saga.commands_from_spec", "runtime.saga.input_once",
			"runtime.saga.state_is_fold", "runtime.saga.log_reachable", "runtime.saga.compensates_stored", "runtime.saga.replies_truthful",
			"runtime.saga.catch_up", "runtime.saga.refusal_not_stable", "runtime.saga.exec_sound", "runtime.saga.exec_reachable"} {
			if !proved[id] {
				t.Errorf("%s: manifest lacks the proved obligation %s", who, id)
			}
		}
		for id := range proved {
			if strings.HasPrefix(id, "runtime.model.") {
				t.Errorf("%s: a saga's manifest records %s (a theorem about an aggregate's runtime)", who, id)
			}
		}
		if m.Arch != "clean" || m.Verification.Model != "verified" || m.Verification.Emission != "not_verified" {
			t.Errorf("%s manifest: arch=%q %+v", who, m.Arch, m.Verification)
		}
	}
	outputs := map[string]string{}
	for _, backend := range []string{"default", "verified"} {
		base := filepath.Join(ws, "ts_"+backend)
		if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--backend", backend, "--entry", "Domain.Fulfillment", "--out", "ts_"+backend+"/gen"); code != 0 {
			t.Fatalf("typescript %s: %d\n%s", backend, code, msg)
		}
		checkManifest("typescript "+backend, filepath.Join(base, "gen"))
		for _, f := range []string{"domain/fulfillment.ts", "application/saga_runner.ts", "application/ports/saga_store.ts",
			"application/ports/command_gateway.ts", "application/ports/participant_feed.ts", "application/ports/checkpoint_store.ts",
			"adapters/gateways/in_memory_saga_store.ts", "adapters/gateways/in_memory_checkpoint_store.ts", "adapters/gateways/sqlite.ts",
			"adapters/gateways/sqlite_saga_store.ts", "adapters/gateways/sqlite_checkpoint_store.ts", "adapters/schema.ts", "main.ts"} {
			if _, err := os.Stat(filepath.Join(base, "gen", filepath.FromSlash(f))); err != nil {
				t.Errorf("typescript %s: missing %s", backend, f)
			}
		}
		checkDependencyRule(t, filepath.Join(base, "gen"))
		os.Remove(filepath.Join(base, "gen", "domainc-manifest.json"))
		cfg, _ := os.ReadFile(filepath.Join(root, "tests", "e2e", "testdata", "cleanarch", "tsconfig.json"))
		os.WriteFile(filepath.Join(base, "tsconfig.json"), cfg, 0o644)
		run(t, base, tsc, "-p", filepath.Join(base, "tsconfig.json"))
		outputs["typescript "+backend] = runScenario(t, "saga ts "+backend,
			exec.Command("node", filepath.Join(root, "tests", "differential", "saga_runner.mjs"), filepath.Join(base, "dist"), scenario))
		if backend == "default" {
			outputs["typescript sqlite"] = runScenario(t, "saga ts sqlite",
				exec.Command("node", filepath.Join(root, "tests", "differential", "saga_runner.mjs"), filepath.Join(base, "dist"), scenario, "sqlite"))
		}
	}
	if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--target", "python", "--entry", "Domain.Fulfillment", "--out", "fulfillment_py"); code != 0 {
		t.Fatalf("python: %d\n%s", code, msg)
	}
	checkManifest("python", filepath.Join(ws, "fulfillment_py"))
	checkDependencyRule(t, filepath.Join(ws, "fulfillment_py"))
	if _, err := exec.LookPath("python3"); err != nil {
		t.Fatal("python3 is required for the saga test (3.9 or later)")
	}
	outputs["python"] = runScenario(t, "saga python",
		exec.Command("python3", "-I", filepath.Join(root, "tests", "differential", "saga_runner.py"), ws, "fulfillment_py", scenario))
	outputs["python sqlite"] = runScenario(t, "saga python sqlite",
		exec.Command("python3", "-I", filepath.Join(root, "tests", "differential", "saga_runner.py"), ws, "fulfillment_py", scenario, "sqlite"))
	golden := filepath.Join(data, "fulfillment.expected.jsonl")
	if *update {
		os.WriteFile(golden, []byte(outputs["typescript default"]), 0o644)
	}
	want, _ := os.ReadFile(golden)
	// the scenario reaches what it is about
	for _, s := range []string{`"completed":true`, `"retry":true`, `"error":"crashed after the participant recorded the command"`,
		`"commandId":"s2/2/0"`, `"result":"duplicate"`, `"error":"a result cannot be recorded as a fact"`, `"error":"invalid input"`,
		`"sagas":["s6"]`, `"changes":3,"checkpoint":4,"recorded":0`, `"error":"a feed name must be non-empty and without /"`, `{"step":"reopen"}`} {
		if !strings.Contains(string(want), s) {
			t.Errorf("the recorded scenario has no %s", s)
		}
	}
	for who, got := range outputs {
		if got != string(want) {
			t.Errorf("%s differs from the recorded output:\n%s", who, got)
		}
	}
	// stage 3d: traces of the model of driving a saga, replayed on the same layers
	if code, msg := runCLIHere(t, "testgen", "--entry", "Domain.Fulfillment", "--runtime", "--out", "fx"); code != 0 {
		t.Fatalf("testgen --runtime for a saga: %d\n%s", code, msg)
	}
	fixtures := filepath.Join(ws, "fx", "fulfillment.saga.fixtures.json")
	checkSagaFixtures(t, fixtures)
	runners := sagaTraceRunners(root, ws, fixtures, map[string]string{"default": "ts_default", "verified": "ts_verified"}, "fulfillment_py")
	for who, r := range runners {
		if out, err := r(); err != nil {
			t.Errorf("%s does not follow the model's traces: %v\n%s", who, err, out)
		}
	}
	// the replay detects a runner that departs from the model
	checkSagaMutations(t, ws, runners, []sagaMutation{
		{"command ids in another order", "ts_default/dist/application/saga_runner.js", [][2]string{{"return `${sagaId}/${c.input}/${c.index}`;", "return `${sagaId}/${c.index}/${c.input}`;"}}, "typescript default", false},
		{"command ids in another order", "fulfillment_py/application/saga_runner.py", [][2]string{{`return "%s/%d/%d" % (saga_id, c.input, c.index)`, `return "%s/%d/%d" % (saga_id, c.index, c.input)`}}, "python", false},
		{"no reading again after a refused record", "ts_default/dist/application/saga_runner.js", [][2]string{{"else {\n                stream = await this.store.load(sagaId);", "else {\n                return { sent, recorded, retry: false, view: v };"}}, "typescript default", false},
		{"no reading again after a refused record", "fulfillment_py/application/saga_runner.py", [][2]string{{"else:\n                stream = self._store.load(saga_id)", "else:\n                return RunResult(sent, recorded, False, v)"}}, "python", false},
		{"every result recorded as accepted", "ts_default/dist/application/saga_runner.js", [][2]string{{`domain.reply(next.command, delivery === "accepted")`, `domain.reply(next.command, true)`}}, "typescript default", false},
		{"every result recorded as accepted", "fulfillment_py/application/saga_runner.py", [][2]string{{`domain.reply(nxt.command, delivery == "accepted")`, `domain.reply(nxt.command, True)`}}, "python", false},
	})
}

// ADR-0067 stage 4: a saga with two commands in flight at once
// (Domain.Checkout: reserve the stock and hold the amount together; undo
// whichever was accepted when the other is refused or the checkout times
// out). The order in which a runner sends them shows in the traces, so a
// runner that sends the last pending command first is detected, as are a
// `deliver` that numbers the events of an append wrongly and a SQLite
// checkpoint store that does not move the checkpoint.
// Stage 5: the checkout books its deadline with the Timer participant and
// cancels it once decided; the timeout arrives as the timer feed, delivered
// with its own checkpoint, sometimes racing a result. Detected too: one
// checkpoint for both feeds, and a saga that does not cancel the deadline.
func TestSagaTwoInFlight(t *testing.T) {
	root := repoRoot(t)
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	if _, err := exec.LookPath("python3"); err != nil {
		t.Fatal("python3 is required for the saga test (3.9 or later)")
	}
	participantLayers(t, root, ws, true)
	for _, backend := range []string{"default", "verified"} {
		base := filepath.Join(ws, "ts_"+backend)
		if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--backend", backend, "--entry", "Domain.Checkout", "--out", "ts_"+backend+"/gen"); code != 0 {
			t.Fatalf("typescript %s: %d\n%s", backend, code, msg)
		}
		checkDependencyRule(t, filepath.Join(base, "gen"))
		os.Remove(filepath.Join(base, "gen", "domainc-manifest.json"))
		cfg, _ := os.ReadFile(filepath.Join(root, "tests", "e2e", "testdata", "cleanarch", "tsconfig.json"))
		os.WriteFile(filepath.Join(base, "tsconfig.json"), cfg, 0o644)
		run(t, base, tsc, "-p", filepath.Join(base, "tsconfig.json"))
	}
	if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--target", "python", "--entry", "Domain.Checkout", "--out", "checkout_py"); code != 0 {
		t.Fatalf("python: %d\n%s", code, msg)
	}
	var m project.Manifest
	mb, _ := os.ReadFile(filepath.Join(ws, "checkout_py", "domainc-manifest.json"))
	json.Unmarshal(mb, &m)
	proved := map[string]bool{}
	for _, o := range m.Obligations {
		if o.Status == "proved" {
			proved[o.ID] = true
		}
	}
	for _, id := range []string{"saga.terminates", "saga.compensates", "saga.compensation_accepted.release",
		"saga.compensation_accepted.cancel_hold", "runtime.saga.exec_sound", "runtime.saga.compensates_stored",
		// stage 5: the deadline (option B: the Timer participant)
		"safety.Domain.Checkout.timedOut_after_completed", "safety.Domain.Checkout.timedOut_gives_up_only_unsettled",
		"safety.Domain.Checkout.timer_cancelled", "safety.Domain.Checkout.deadline_fires_once",
		"safety.Domain.Checkout.deadline_cancelled_no_fire", "safety.Domain.Checkout.deadline_not_early"} {
		if !proved[id] {
			t.Errorf("the checkout manifest lacks the proved obligation %s (%v)", id, proved)
		}
	}
	if code, msg := runCLIHere(t, "testgen", "--entry", "Domain.Checkout", "--runtime", "--out", "fx"); code != 0 {
		t.Fatalf("testgen --runtime: %d\n%s", code, msg)
	}
	fixtures := filepath.Join(ws, "fx", "checkout.saga.fixtures.json")
	checkSagaFixtures(t, fixtures)
	checkTimerFixtures(t, fixtures)
	// two commands await their results at once somewhere in the traces
	var fx struct {
		Traces []struct {
			Steps []struct {
				Expect struct {
					Pending []string `json:"pending"`
				} `json:"expect"`
			} `json:"steps"`
		} `json:"traces"`
	}
	b, _ := os.ReadFile(fixtures)
	json.Unmarshal(b, &fx)
	two := 0
	for _, tr := range fx.Traces {
		for _, st := range tr.Steps {
			if len(st.Expect.Pending) >= 2 {
				two++
			}
		}
	}
	if two == 0 {
		t.Error("no step of the checkout traces has two commands in flight")
	}
	runners := sagaTraceRunners(root, ws, fixtures, map[string]string{"default": "ts_default", "verified": "ts_verified"}, "checkout_py")
	for who, r := range runners {
		if out, err := r(); err != nil {
			t.Errorf("%s does not follow the model's traces: %v\n%s", who, err, out)
		}
	}
	checkSagaMutations(t, ws, runners, []sagaMutation{
		{"the last pending command sent first", "ts_default/dist/application/saga_runner.js", [][2]string{{"const next = v.pending[0];", "const next = v.pending[v.pending.length - 1];"}}, "typescript default", false},
		{"the last pending command sent first", "checkout_py/application/saga_runner.py", [][2]string{{"nxt = v.pending[0]", "nxt = v.pending[-1]"}}, "python", false},
		{"events of an append numbered alike", "ts_default/dist/application/saga_runner.js", [][2]string{{"change.version + i + 1", "change.version + 1"}}, "typescript default", false},
		{"events of an append numbered alike", "checkout_py/application/saga_runner.py", [][2]string{{"change.version + i + 1", "change.version + 1"}}, "python sqlite", false},
		{"a SQLite checkpoint that does not move", "ts_default/dist/adapters/gateways/sqlite_checkpoint_store.js", [][2]string{{"DO UPDATE SET sequence = excluded.sequence", "DO NOTHING"}}, "typescript default sqlite", false},
		{"a SQLite checkpoint that does not move", "checkout_py/adapters/gateways/sqlite_checkpoint_store.py", [][2]string{{"DO UPDATE SET sequence = excluded.sequence", "DO NOTHING"}}, "python sqlite", false},
		// stage 5: the two feeds share one checkpoint
		{name: "one checkpoint for both feeds", file: "ts_default/dist/application/saga_runner.js", edits: [][2]string{{"const key = `saga-feed:${feed}`;", "const key = `saga-feed:parts`;"}}, who: "typescript default"},
		{name: "one checkpoint for both feeds", file: "checkout_py/application/saga_runner.py", edits: [][2]string{{"key = \"saga-feed:\" + feed", "key = \"saga-feed:parts\""}}, who: "python sqlite"},
		// stage 5: the deadline is not cancelled once the outcome is decided
		// (every call of cancelTimerCmd in the generated react dropped)
		{name: "no timer.cancel after the outcome", file: "ts_default/dist/domain/checkout.js", edits: [][2]string{{`Domain_Checkout_cancelTimerCmd\(_arg\[0\]\), `, ""}}, who: "typescript default", re: true},
		{name: "no timer.cancel after the outcome", file: "checkout_py/domain/checkout.py", edits: [][2]string{{`\(Domain_Checkout_cancelTimerCmd\(arg\[0\]\),\) \+ `, "() + "}}, who: "python", re: true},
		// stage 6: the participants' generated event stores
		{name: "sagaChangesSince lists the append at the checkpoint", file: "inventory_ts/dist/adapters/gateways/in_memory_event_store.js", edits: [][2]string{{"change.sequence > sequence", "change.sequence >= sequence"}}, who: "typescript default"},
		{name: "sagaChangesSince lists the append at the checkpoint", file: "inventory_py/adapters/gateways/sqlite_event_store.py", edits: [][2]string{{"WHERE s.sequence > ?", "WHERE s.sequence >= ?"}}, who: "python sqlite"},
		{name: "an append recorded with another saga id", file: "inventory_ts/dist/adapters/gateways/in_memory_event_store.js", edits: [][2]string{{"aggregateId, sagaId, version: expectedVersion", "aggregateId, sagaId: aggregateId, version: expectedVersion"}}, who: "typescript default"},
		{name: "an append recorded with another saga id", file: "inventory_py/adapters/gateways/sqlite_event_store.py", edits: [][2]string{{"(cursor.lastrowid, saga_id)", "(cursor.lastrowid, aggregate_id)"}}, who: "python sqlite"},
		{name: "SQLite appends not in sequence order", file: "inventory_ts/dist/adapters/gateways/sqlite_event_store.js", edits: [][2]string{{"ORDER BY s.sequence", "ORDER BY s.sequence DESC"}}, who: "typescript default sqlite"},
		{name: "SQLite appends not in sequence order", file: "inventory_py/adapters/gateways/sqlite_event_store.py", edits: [][2]string{{"ORDER BY s.sequence", "ORDER BY s.sequence DESC"}}, who: "python sqlite"},
	})
}

// participantLayers: the --arch clean output of the aggregate entry
// Domain.Inventory, whose generated event stores (in memory, SQLite) are the
// feeds the saga traces append to and `deliver` reads (ADR-0067 stage 6): the
// Python package ws/inventory_py and, with ts, the compiled TypeScript in
// ws/inventory_ts/dist (the working directory is ws). Generated before any
// domainc.toml is written to ws.
func participantLayers(t *testing.T, root, ws string, ts bool) {
	t.Helper()
	if ts {
		base := filepath.Join(ws, "inventory_ts")
		if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--entry", "Domain.Inventory", "--out", "inventory_ts/gen"); code != 0 {
			t.Fatalf("participant typescript: %d\n%s", code, msg)
		}
		os.Remove(filepath.Join(base, "gen", "domainc-manifest.json"))
		cfg, _ := os.ReadFile(filepath.Join(root, "tests", "e2e", "testdata", "cleanarch", "tsconfig.json"))
		os.WriteFile(filepath.Join(base, "tsconfig.json"), cfg, 0o644)
		run(t, base, filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc"), "-p", filepath.Join(base, "tsconfig.json"))
	}
	if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--target", "python", "--entry", "Domain.Inventory", "--out", "inventory_py"); code != 0 {
		t.Fatalf("participant python: %d\n%s", code, msg)
	}
}

// checkTimerFixtures: the traces reach the cases of the deadline (ADR-0067
// stage 5): the timer feed delivered, again after its checkpoint was lost, a
// timeout delivered after the checkout completed, and a result racing a
// timeout (the other process delivered the timer feed between the send and
// the recording of its result).
func checkTimerFixtures(t *testing.T, path string) {
	t.Helper()
	var fx struct {
		Outcomes map[string]int `json:"outcomes"`
	}
	b, _ := os.ReadFile(path)
	json.Unmarshal(b, &fx)
	for _, k := range []string{"timer.emit", "timer.recorded", "timer.lost", "timer.after_completed", "send.race", "send.race.recorded"} {
		if fx.Outcomes[k] == 0 {
			t.Errorf("the checkout traces never reach %s (%v)", k, fx.Outcomes)
		}
	}
}

// sagaMutation: an edit of a generated file that makes the runner, an
// adapter, or the saga's code depart from the model; `who` names the replay
// that must detect it. With `re`, each edit is a regular expression replaced
// everywhere (at least once); otherwise a string found exactly once.
type sagaMutation struct {
	name, file string
	edits      [][2]string
	who        string
	re         bool
}

// checkSagaMutations: each mutation is detected by the replay of the traces.
func checkSagaMutations(t *testing.T, ws string, runners map[string]func() (string, error), ms []sagaMutation) {
	t.Helper()
	for _, m := range ms {
		path := filepath.Join(ws, filepath.FromSlash(m.file))
		orig, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		mutated := string(orig)
		for _, e := range m.edits {
			if m.re {
				rx := regexp.MustCompile(e[0])
				if !rx.MatchString(mutated) {
					t.Fatalf("mutation %q: %q does not match %s", m.name, e[0], m.file)
				}
				mutated = rx.ReplaceAllLiteralString(mutated, e[1])
				continue
			}
			if strings.Count(mutated, e[0]) != 1 {
				t.Fatalf("mutation %q: %q is not in %s exactly once", m.name, e[0], m.file)
			}
			mutated = strings.Replace(mutated, e[0], e[1], 1)
		}
		os.WriteFile(path, []byte(mutated), 0o644)
		if out, err := runners[m.who](); err == nil {
			t.Errorf("%s with the mutation %q follows the model's traces:\n%s", m.who, m.name, out)
		}
		os.WriteFile(path, orig, 0o644)
	}
}

// sagaTraceRunners: replays of the saga traces on the compiled TypeScript
// (each backend; the default one also over SQLite) and the Python package
// (in memory and over SQLite). ADR-0067 stage 4. Stage 6: the feeds are the
// event stores of the participant layers of participantLayers.
func sagaTraceRunners(root, ws, fixtures string, ts map[string]string, pyPkg string) map[string]func() (string, error) {
	node := func(dir string, extra ...string) func() (string, error) {
		return func() (string, error) {
			args := append([]string{filepath.Join(root, "tests", "differential", "saga_conformance.mjs"), filepath.Join(ws, dir, "dist"), filepath.Join(ws, "inventory_ts", "dist"), fixtures}, extra...)
			out, err := exec.Command("node", args...).Output()
			return string(out), err
		}
	}
	python := func(extra ...string) func() (string, error) {
		return func() (string, error) {
			for _, pkg := range []string{pyPkg, "inventory_py"} {
				exec.Command("find", filepath.Join(ws, pkg), "-name", "__pycache__", "-prune", "-exec", "rm", "-rf", "{}", ";").Run()
			}
			args := append([]string{"-I", filepath.Join(root, "tests", "differential", "saga_conformance.py"), ws, pyPkg, "inventory_py", fixtures}, extra...)
			out, err := exec.Command("python3", args...).Output()
			return string(out), err
		}
	}
	runners := map[string]func() (string, error){
		"python":        python(),
		"python sqlite": python("sqlite"),
	}
	for backend, dir := range ts {
		runners["typescript "+backend] = node(dir)
		if backend == "default" {
			runners["typescript default sqlite"] = node(dir, "sqlite")
		}
	}
	return runners
}

// checkSagaFixtures: the traces reach every kind of event they are about.
func checkSagaFixtures(t *testing.T, path string) {
	t.Helper()
	var fx struct {
		Kind     string         `json:"kind"`
		Outcomes map[string]int `json:"outcomes"`
		Traces   []json.RawMessage
	}
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, &fx); err != nil || fx.Kind != "saga" || len(fx.Traces) == 0 {
		t.Fatalf("saga fixtures: %v kind=%q traces=%d", err, fx.Kind, len(fx.Traces))
	}
	for _, k := range []string{"fact.recorded", "fact.duplicate", "send.accepted", "send.refused", "send.retry", "send.crash",
		"send.interrupt", "reply.done", "reply.duplicate", "other.accepted", "other.refused",
		// stage 4: appends delivered, again after a lost checkpoint, a crash, or by the other process
		"emit", "deliver.recorded", "deliver.duplicate", "deliver.lost", "deliver.crash", "deliver.interrupt"} {
		if fx.Outcomes[k] == 0 {
			t.Errorf("the saga traces never reach %s (%v)", k, fx.Outcomes)
		}
	}
}

// ADR-0067 stage 3d: a project-side saga ([[saga]] in domainc.toml) over the
// participants it imports. `check` proves the saga's obligations under their
// ids and the theorems of the model of driving a saga; `generate --arch clean`
// emits the layers that drive it; `testgen --runtime` writes the traces they
// follow. A [[saga]] without a required obligation is refused before any
// Lean code runs.
func TestProjectSaga(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	participantLayers(t, root, ws, false)
	src, err := os.ReadFile(filepath.Join(root, "examples", "fulfillment", "Fulfillment.lean"))
	if err != nil {
		t.Fatal(err)
	}
	os.MkdirAll(filepath.Join(ws, "spec"), 0o755)
	os.WriteFile(filepath.Join(ws, "spec", "ShopSaga.lean"), src, 0o644)
	const base = `schema_version = 1
[project]
root = "."
entry = "Shop"
[compiler]
verification = "strict"
[output]
target = "typescript"
dir = "generated"
[trust]
run_project_lean = true
[[saga]]
name = "Shop"
module = "ShopSaga"
source = "spec/ShopSaga.lean"
safety = ["Domain.Fulfillment.compensation_reserve", "Domain.Fulfillment.replyTo_reply"]
ir_decls = ["Domain.Fulfillment.initial", "Domain.Fulfillment.react", "Domain.Fulfillment.terminal", "Domain.Fulfillment.completed", "Domain.Fulfillment.replyTo", "Domain.Fulfillment.reply", "Domain.Fulfillment.compensation"]
terminates = "Domain.Fulfillment.terminates"
compensates = "Domain.Fulfillment.compensates"
`
	os.WriteFile(filepath.Join(ws, "domainc.toml"), []byte(base), 0o644)
	if code, msg := runCLIHere(t, "check", "--entry", "Shop"); code == 0 || !strings.Contains(msg, "compensation_accepted") {
		t.Errorf("a [[saga]] without compensation_accepted: %d\n%s", code, msg)
	}
	os.WriteFile(filepath.Join(ws, "domainc.toml"), []byte(base+`compensation_accepted = ["release", "Domain.Fulfillment.release_accepted"]
`), 0o644)
	code, msg := runCLIHere(t, "check", "--entry", "Shop")
	if code != 0 {
		t.Fatalf("check: %d\n%s", code, msg)
	}
	if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--target", "python", "--entry", "Shop", "--out", "shop_py"); code != 0 {
		t.Fatalf("generate: %d\n%s", code, msg)
	}
	var m project.Manifest
	mb, _ := os.ReadFile(filepath.Join(ws, "shop_py", "domainc-manifest.json"))
	json.Unmarshal(mb, &m)
	proved := map[string]bool{}
	for _, o := range m.Obligations {
		if o.Status == "proved" {
			proved[o.ID] = true
		}
	}
	for _, id := range []string{"saga.terminates", "saga.compensates", "saga.compensation_accepted.release",
		"runtime.saga.command_once", "runtime.saga.compensates_stored", "runtime.saga.replies_truthful"} {
		if !proved[id] {
			t.Errorf("the project saga's manifest lacks the proved obligation %s (%v)", id, proved)
		}
	}
	for _, f := range []string{"application/saga_runner.py", "adapters/gateways/sqlite_saga_store.py", "main.py"} {
		if _, err := os.Stat(filepath.Join(ws, "shop_py", filepath.FromSlash(f))); err != nil {
			t.Errorf("missing %s", f)
		}
	}
	if code, msg := runCLIHere(t, "testgen", "--entry", "Shop", "--runtime", "--out", "fx"); code != 0 {
		t.Fatalf("testgen --runtime: %d\n%s", code, msg)
	}
	fixtures := filepath.Join(ws, "fx", "shop.saga.fixtures.json")
	checkSagaFixtures(t, fixtures)
	for _, mode := range []string{"memory", "sqlite"} {
		if out, err := exec.Command("python3", "-I", filepath.Join(root, "tests", "differential", "saga_conformance.py"), ws, "shop_py", "inventory_py", fixtures, mode).Output(); err != nil {
			t.Errorf("the project saga's layers do not follow the model's traces (%s): %v\n%s", mode, err, out)
		}
	}
}

// ADR-0067 stage 7: several OS processes drive the same sagas over the same
// SQLite files at once (saga_stress.mjs / .py): recordFact, runOnce, deliver,
// appends to the feeds, lost checkpoints, processes killed in the middle and
// replaced. Afterwards everything is settled and checked: no input recorded
// twice, each command applied or refused at most once and recorded as the
// participant recorded it, the stored logs reachable in the model, every feed
// event recorded exactly once, compensations and the timer's cancel issued. A
// random check with fixed seeds, for Checkout and Fulfillment, in TypeScript
// and Python; a mutation is detected when one of six seeds fails (it stops
// at the first).
func TestSagaConcurrentSqlite(t *testing.T) {
	root := repoRoot(t)
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	if _, err := exec.LookPath("python3"); err != nil {
		t.Fatal("python3 is required for the saga test (3.9 or later)")
	}
	participantLayers(t, root, ws, true)
	seeds := []string{"1", "2", "3"}
	type stress struct {
		ts, py func(seed string) (string, error)
	}
	runs := map[string]stress{}
	for _, s := range []struct{ entry, stem string }{{"Domain.Checkout", "checkout"}, {"Domain.Fulfillment", "fulfillment"}} {
		base := filepath.Join(ws, s.stem+"_ts")
		if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--entry", s.entry, "--out", s.stem+"_ts/gen"); code != 0 {
			t.Fatalf("typescript %s: %d\n%s", s.entry, code, msg)
		}
		os.Remove(filepath.Join(base, "gen", "domainc-manifest.json"))
		cfg, _ := os.ReadFile(filepath.Join(root, "tests", "e2e", "testdata", "cleanarch", "tsconfig.json"))
		os.WriteFile(filepath.Join(base, "tsconfig.json"), cfg, 0o644)
		run(t, base, tsc, "-p", filepath.Join(base, "tsconfig.json"))
		if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--target", "python", "--entry", s.entry, "--out", s.stem+"_py"); code != 0 {
			t.Fatalf("python %s: %d\n%s", s.entry, code, msg)
		}
		if code, msg := runCLIHere(t, "testgen", "--entry", s.entry, "--runtime", "--out", "fx"); code != 0 {
			t.Fatalf("testgen --runtime %s: %d\n%s", s.entry, code, msg)
		}
		fixtures := filepath.Join(ws, "fx", s.stem+".saga.fixtures.json")
		stem := s.stem
		runs[s.stem] = stress{
			ts: func(seed string) (string, error) {
				out, err := exec.Command("node", filepath.Join(root, "tests", "differential", "saga_stress.mjs"),
					filepath.Join(ws, stem+"_ts", "dist"), filepath.Join(ws, "inventory_ts", "dist"), fixtures, seed).Output()
				return string(out), err
			},
			py: func(seed string) (string, error) {
				for _, pkg := range []string{stem + "_py", "inventory_py"} {
					exec.Command("find", filepath.Join(ws, pkg), "-name", "__pycache__", "-prune", "-exec", "rm", "-rf", "{}", ";").Run()
				}
				out, err := exec.Command("python3", "-I", filepath.Join(root, "tests", "differential", "saga_stress.py"),
					ws, stem+"_py", "inventory_py", fixtures, seed).Output()
				return string(out), err
			},
		}
	}
	kills := 0
	for stem, r := range runs {
		for _, seed := range seeds {
			for lang, f := range map[string]func(string) (string, error){"typescript": r.ts, "python": r.py} {
				out, err := f(seed)
				if err != nil {
					t.Errorf("%s %s, seed %s: the concurrent run breaks a check: %v\n%s", stem, lang, seed, err, out)
				}
				var res struct {
					Counts map[string]int `json:"counts"`
				}
				json.Unmarshal([]byte(out), &res)
				kills += res.Counts["kills"]
			}
		}
	}
	if kills == 0 {
		t.Error("no process was killed in the middle in any run")
	}
	// mutations: detected when one of the seeds fails
	for _, m := range []struct {
		name, file string
		edits      [][2]string
		lang       string
	}{
		{"a saga store that records without comparing the version", "checkout_ts/dist/adapters/gateways/sqlite_saga_store.js",
			[][2]string{{"return { ok: false, actualVersion: actual };", ";"}, {".run(sagaId, actual + 1, inputId", ".run(sagaId, expectedVersion + 1, inputId"}}, "typescript"},
		{"a saga store that records without comparing the version", "checkout_py/adapters/gateways/sqlite_saga_store.py",
			[][2]string{{"return VersionConflict(actual)", "pass"}, {"(saga_id, actual + 1, input_id", "(saga_id, expected_version + 1, input_id"}}, "python"},
		{"a participant that does not look up the command id", "inventory_ts/dist/adapters/gateways/sqlite_event_store.js",
			[][2]string{{"if (commandId !== undefined) {\n                const recorded = this.recorded(aggregateId, commandId);\n                if (recorded !== undefined)\n                    return { ok: false, duplicate: true, events: recorded };\n", "if (commandId !== undefined) {\n"}}, "typescript"},
		{"a participant that does not look up the command id", "inventory_py/adapters/gateways/sqlite_event_store.py",
			[][2]string{{"            if command_id is not None:\n                recorded = self._recorded(aggregate_id, command_id)\n                if recorded is not None:\n                    return Duplicate(recorded)\n", "            if command_id is not None:\n"}}, "python"},
	} {
		path := filepath.Join(ws, filepath.FromSlash(m.file))
		orig, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		mutated := string(orig)
		for _, e := range m.edits {
			if strings.Count(mutated, e[0]) != 1 {
				t.Fatalf("mutation %q: %q is not in %s exactly once", m.name, e[0], m.file)
			}
			mutated = strings.Replace(mutated, e[0], e[1], 1)
		}
		os.WriteFile(path, []byte(mutated), 0o644)
		f := runs["checkout"].ts
		if m.lang == "python" {
			f = runs["checkout"].py
		}
		detected := false
		for _, seed := range []string{"1", "2", "3", "4", "5", "6"} {
			if _, err := f(seed); err != nil {
				detected = true
				break
			}
		}
		if !detected {
			t.Errorf("%s with the mutation %q passes every seed", m.lang, m.name)
		}
		os.WriteFile(path, orig, 0o644)
	}
}
