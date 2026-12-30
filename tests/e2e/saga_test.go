//go:build e2e

package e2e

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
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
func TestSagaRunner(t *testing.T) {
	root := repoRoot(t)
	data := filepath.Join(root, "tests", "e2e", "testdata", "saga")
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	scenario := filepath.Join(data, "fulfillment.scenario.json")
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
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
			"runtime.saga.catch_up", "runtime.saga.refusal_not_stable"} {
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
	// a saga has no aggregate runtime traces (stage 3d)
	if code, msg := runCLIHere(t, "testgen", "--entry", "Domain.Fulfillment", "--runtime", "--out", "fx"); code == 0 || !strings.Contains(msg, "ADR-0067 stage 3d") {
		t.Errorf("testgen --runtime for a saga: %d\n%s", code, msg)
	}
}
