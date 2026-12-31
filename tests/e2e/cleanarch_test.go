//go:build e2e

// Python backend (ADR-0046) and the clean-architecture layout (ADR-0047).
package e2e

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/yukiharada1228/domainc/internal/cli"
	"github.com/yukiharada1228/domainc/internal/project"
	"github.com/yukiharada1228/domainc/internal/toolchain"
)

// python3 runs the generated Python in isolated mode (-I: no user site, no
// environment variables, the script's directory is not on the module path).
func python3(t *testing.T, dir string, args ...string) (string, error) {
	t.Helper()
	if _, err := exec.LookPath("python3"); err != nil {
		t.Fatal("python3 is required for the Python backend tests (3.9 or later)")
	}
	// -B: no bytecode cache. A mutation that keeps the file size, written
	// within the second the original was compiled, would otherwise run the
	// stale .pyc of the original and go unnoticed (#254)
	cmd := exec.Command("python3", append([]string{"-I", "-B"}, args...)...)
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	return string(out), err
}

// The entries whose single-module Python output (`generate --target python`)
// the e2e tests generate: TestPythonIRBackend runs them against the Lean
// fixtures, TestPythonModulesStrictTypes type-checks them.
var pythonIREntries = []struct{ entry, stem string }{{"Domain.Account", "account"}, {"Domain.Ledger", "ledger"}, {"Domain.Bank", "bank"}, {"Domain.Subscription", "subscription"}, {"Domain.Inventory", "inventory"}, {"Test.Variants", "variants"}, {"Test.Options", "options"}, {"Test.ListOps", "listops"}}

// ADR-0046: the Python backend for pure IR logic, against the Lean fixtures
// (generated functions and façade) and the coverage of every IR construct.
func TestPythonIRBackend(t *testing.T) {
	root := repoRoot(t)
	harness := filepath.Join(root, "tests", "differential", "py_harness.py")
	for _, en := range pythonIREntries {
		worker := ""
		if strings.HasPrefix(en.entry, "Test.") {
			worker = "domainc-worker-test"
		}
		t.Setenv("DOMAINC_WORKER_NAME", worker)
		ws := t.TempDir()
		t.Chdir(ws)
		t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
		var o, e bytes.Buffer
		a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
		if code := a.Run(context.Background(), []string{"generate", "--entry", en.entry, "--target", "python", "--out", "gen"}); code != 0 {
			t.Fatalf("%s: %d\n%s%s", en.entry, code, o.String(), e.String())
		}
		if code := a.Run(context.Background(), []string{"testgen", "--entry", en.entry}); code != 0 {
			t.Fatalf("testgen %s", en.entry)
		}
		src := filepath.Join(ws, "gen", en.stem+".py")
		b, _ := os.ReadFile(src)
		// standard library only
		for _, line := range strings.Split(string(b), "\n") {
			if (strings.HasPrefix(line, "import ") || strings.HasPrefix(line, "from ")) &&
				!regexp.MustCompile(`^(from __future__ import annotations|from dataclasses import |from enum import |import re as _re|from typing import )`).MatchString(line) {
				t.Errorf("%s imports outside the allowed standard modules: %s", en.entry, line)
			}
		}
		fixtures := filepath.Join(ws, "fixtures", en.stem+".fixtures.json")
		out, err := python3(t, ws, harness, filepath.Join(ws, "gen"), en.stem, fixtures)
		if err != nil || !strings.Contains(out, `"failures":0`) || strings.Contains(out, `"total":0`) || strings.Contains(out, `"api":0}`) {
			t.Errorf("%s (every entry also runs through the façade): %v %s", en.entry, err, out)
		}
		// a conversion error in the façade is caught by the fixtures: swap the
		// first two attributes of the first record descriptor
		if en.entry == "Domain.Inventory" {
			re := regexp.MustCompile(`(_D_\w+: Any = \("rec", \([^()]*\), \(.*\), \w+, \()("\w+"), ("\w+")`)
			mut := re.ReplaceAll(b, []byte("${1}${3}, ${2}"))
			if bytes.Equal(mut, b) {
				t.Fatalf("façade mutation did not apply")
			}
			os.WriteFile(src, mut, 0o644)
			mo, _ := python3(t, ws, harness, filepath.Join(ws, "gen"), en.stem, fixtures)
			if !strings.Contains(mo, "facade mismatch") || strings.Contains(mo, `"failures":0`) {
				t.Errorf("swapped façade attributes were not detected: %s", mo)
			}
		}
	}
	// every IR construct, and rejection of malformed input
	ws := t.TempDir()
	run(t, ws, filepath.Join(root, "compiler", ".lake", "build", "bin", "irts-selftest"), filepath.Join(ws, "gen"))
	out, err := python3(t, ws, harness, filepath.Join(ws, "gen", "pycover"), "cover", filepath.Join(ws, "gen", "cases.json"))
	if err != nil || !strings.Contains(out, `"failures":0`) || !strings.Contains(out, `"rejected":6`) {
		t.Errorf("python coverage: %v %s", err, out)
	}
	// a finite state machine has no Python output: refused, nothing written
	t.Setenv("DOMAINC_WORKER_NAME", "")
	t.Chdir(t.TempDir())
	if code, msg := runCLIHere(t, "generate", "--entry", "Domain.Order", "--target", "python", "--out", "gen"); code != 3 || !strings.Contains(msg, "E_TARGET") {
		t.Errorf("machine entry with --target python: %d %s", code, msg)
	}
}

// layerOf maps a file of a layout (path relative to its root) to its layer.
func layerOf(rel string) string {
	seg := strings.Split(filepath.ToSlash(rel), "/")[0]
	if len(strings.Split(filepath.ToSlash(rel), "/")) == 1 {
		return "main" // main.ts, main.py, __init__.py at the root
	}
	return seg
}

// The dependency rule: imports point inwards only (domain <- application <-
// adapters <- main), and the domain imports nothing of the layout. The
// conformance kit (ADR-0056) stands outside: it may import every layer, and
// no layer imports it.
func checkDependencyRule(t *testing.T, dir string) {
	t.Helper()
	violations, n := dependencyViolations(dir)
	for _, v := range violations {
		t.Error(v)
	}
	if n == 0 {
		t.Errorf("no imports found in %s", dir)
	}
}

// dependencyViolations returns the imports that break the rule and the
// number of relative imports inspected.
func dependencyViolations(dir string) ([]string, int) {
	allowed := map[string][]string{
		"domain":      {},
		"application": {"domain", "application"},
		"adapters":    {"domain", "application", "adapters"},
		"main":        {"domain", "application", "adapters", "main"},
		"conformance": {"domain", "application", "adapters", "main", "conformance"},
	}
	tsImport := regexp.MustCompile(`(?m)^import .* from "(\.[^"]*)";$`)
	pyImport := regexp.MustCompile(`(?m)^from (\.+)([\w.]*) import `)
	n := 0
	var violations []string
	filepath.WalkDir(dir, func(p string, d os.DirEntry, err error) error {
		if err != nil || d.IsDir() || !(strings.HasSuffix(p, ".ts") || strings.HasSuffix(p, ".py")) {
			return err
		}
		rel, _ := filepath.Rel(dir, p)
		rel = filepath.ToSlash(rel)
		from := layerOf(rel)
		b, _ := os.ReadFile(p)
		var targets []string
		for _, m := range tsImport.FindAllStringSubmatch(string(b), -1) {
			targets = append(targets, filepath.ToSlash(filepath.Join(filepath.Dir(rel), m[1])))
		}
		for _, m := range pyImport.FindAllStringSubmatch(string(b), -1) {
			base := filepath.Dir(rel)
			for i := 1; i < len(m[1]); i++ {
				base = filepath.Dir(base)
			}
			mod := strings.ReplaceAll(m[2], ".", "/")
			if mod == "" {
				mod = "x" // `from .. import name`: a module of that package
			}
			targets = append(targets, filepath.ToSlash(filepath.Join(base, mod, "x")))
		}
		for _, tgt := range targets {
			n++
			to := layerOf(tgt)
			ok := false
			for _, a := range allowed[from] {
				ok = ok || a == to
			}
			if !ok || strings.HasPrefix(tgt, "..") {
				violations = append(violations, fmt.Sprintf("%s (%s layer) imports %s (%s layer)", rel, from, tgt, to))
			}
		}
		return nil
	})
	return violations, n
}

// The checker itself: it must report an import that points outwards.
func TestDependencyRuleChecker(t *testing.T) {
	dir := t.TempDir()
	files := map[string]string{
		"domain/d.ts":                 "export const x = 1;\n",
		"application/usecases/ok.ts":  "import * as d from \"../../domain/d.js\";\nimport type { P } from \"../ports/p.js\";\n",
		"application/usecases/bad.ts": "import { S } from \"../../adapters/gateways/s.js\";\n",
		"domain/bad.ts":               "import * as h from \"../application/command_handler.js\";\n",
		"adapters/bad.py":             "from ..main import create_controller\n",
		"application/usecases/bad.py": "from ...adapters import schema\n",
		"application/usecases/ok.py":  "from ...domain import d as domain\nfrom .. import command_handler as handler\nfrom ..ports.event_store import EventStore\n",
		"adapters/controllers/ok.py":  "from ...application.usecases.x import XInputPort\nfrom .. import schema\n",
		"application/escape.py":       "from ...elsewhere import x\n",
		"conformance/ok.ts":           "import * as app from \"../main.js\";\nimport * as schema from \"../adapters/schema.js\";\n",
		"adapters/kit.ts":             "import { checkAdapters } from \"../conformance/adapter_conformance.js\";\n",
		"adapters/kit.py":             "from ..conformance import adapter_conformance\n",
	}
	for n, c := range files {
		p := filepath.Join(dir, filepath.FromSlash(n))
		os.MkdirAll(filepath.Dir(p), 0o755)
		os.WriteFile(p, []byte(c), 0o644)
	}
	violations, n := dependencyViolations(dir)
	got := strings.Join(violations, "\n")
	for _, bad := range []string{"application/usecases/bad.ts", "domain/bad.ts", "adapters/bad.py", "application/usecases/bad.py", "application/escape.py", "adapters/kit.ts", "adapters/kit.py"} {
		if !strings.Contains(got, bad+" (") {
			t.Errorf("%s was not reported:\n%s", bad, got)
		}
	}
	if len(violations) != 7 || n != 16 {
		t.Errorf("want 7 violations among 16 imports, got %d among %d:\n%s", len(violations), n, got)
	}
}

func runScenario(t *testing.T, name string, cmd *exec.Cmd) string {
	t.Helper()
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("%s: %v\n%s", name, err, out)
	}
	return string(out)
}

// ADR-0047: `generate --arch clean` for a decider with a `kind` record
// command (Subscription, registered), one with variant commands (Approval, a
// project-side domain), and the other command shapes (an enum, a record
// without `kind`, names that collide with the layout's own). The TypeScript
// output compiles under strict tsc; the same scenario driven through the
// controller gives the same view models in TypeScript (both backends for the
// examples) and Python, equal to the recorded ones; imports obey the
// dependency rule.
func TestCleanArchitecture(t *testing.T) {
	root := repoRoot(t)
	data := filepath.Join(root, "tests", "e2e", "testdata", "cleanarch")
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	shapes := filepath.Join("tests", "e2e", "testdata", "cleanarch-shapes")
	for _, d := range []struct {
		name     string
		entry    []string // extra CLI arguments selecting the entry
		project  string   // project to copy (project-side domain), relative to the repository
		useCase  string   // one of its use case files
		backends []string // TypeScript backends to run
		query    string   // one of its query files (ADR-0048); empty: command side only
	}{
		{"subscription", []string{"--entry", "Domain.Subscription"}, "", "start_trial", []string{"default", "verified"}, "billing_covers"},
		{"approval", nil, filepath.Join("examples", "approval"), "send_back", []string{"default", "verified"}, ""},
		// the other command shapes (see the project's domainc.toml); Tricky
		// has two read models, Meter registers its write model's fold as one
		{"tricky", []string{"--entry", "Tricky"}, shapes, "pass", []string{"default"}, "first_at_least"},
		{"toggle", []string{"--entry", "Toggle"}, shapes, "turn_on", []string{"default"}, ""},
		{"meter", []string{"--entry", "Meter"}, shapes, "execute", []string{"default"}, "room_under"},
	} {
		ws := t.TempDir()
		if d.project != "" {
			for _, f := range []string{"spec", "domainc.toml"} {
				if err := exec.Command("cp", "-R", filepath.Join(root, d.project, f), ws).Run(); err != nil {
					t.Fatal(err)
				}
			}
		}
		t.Chdir(ws)
		t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
		scenario := filepath.Join(data, d.name+".scenario.json")
		outputs := map[string]string{}
		for _, backend := range d.backends {
			base := filepath.Join(ws, "ts_"+backend)
			args := append([]string{"generate", "--arch", "clean", "--backend", backend, "--out", "ts_" + backend + "/gen"}, d.entry...)
			if code, msg := runCLIHere(t, args...); code != 0 {
				t.Fatalf("%s %s: %d\n%s", d.name, backend, code, msg)
			}
			var m project.Manifest
			mb, _ := os.ReadFile(filepath.Join(base, "gen", "domainc-manifest.json"))
			json.Unmarshal(mb, &m)
			if m.Arch != "clean" || m.Target != "typescript" || m.Verification.Model != "verified" || m.Verification.Emission != "not_verified" ||
				(backend == "verified") != (m.Verification.Backend == "verified") {
				t.Errorf("%s %s manifest: arch=%q target=%q %+v", d.name, backend, m.Arch, m.Target, m.Verification)
			}
			// ADR-0049: the theorems about the model of the generated procedure
			// are audited and recorded; those about read models only with read models
			proved := map[string]bool{}
			for _, o := range m.Obligations {
				if o.Status == "proved" {
					proved[o.ID] = true
				}
			}
			for _, id := range []string{"runtime.model.reachable_inv", "runtime.model.reachable_safe", "runtime.model.stream_prefix", "runtime.model.append_decided_on_stream",
				"runtime.model.freachable_inv", "runtime.model.freachable_safe", "runtime.model.fault_keeps_stream",
				"runtime.model.applied_at_most_once", "runtime.model.stream_is_log", "runtime.model.result_stable", "runtime.model.ireachable_freachable",
				"runtime.model.resent_command_applies_twice", "runtime.model.resent_command_with_id_applies_once",
				"runtime.model.torn_append_breaks_invariants"} {
				if !proved[id] {
					t.Errorf("%s %s: manifest lacks the proved obligation %s", d.name, backend, id)
				}
			}
			for _, id := range []string{"runtime.model.read_model_is_projection", "runtime.model.read_model_history_valid", "runtime.model.read_model_current", "runtime.model.rm_position_mono", "runtime.model.catch_up",
				"runtime.model.freachable_read_model", "runtime.model.recover",
				"runtime.model.mreachable_view", "runtime.model.mreachable_read_model", "runtime.model.read_models_consistent",
				"runtime.model.receive_is_apply", "runtime.model.mcatch_up", "runtime.model.dispatch_all", "runtime.model.blind_delivery_counts_twice",
				"runtime.model.creachable_safe", "runtime.model.corrupt_position_defeats_catch_up", "runtime.model.scrub_recovers",
				"runtime.model.rebuild_recovers", "runtime.model.rebuild_restores_inv", "runtime.model.rebuild_creachable",
				// ADR-0059: generations
				"runtime.model.stale_save_refused", "runtime.model.rebuild_live_inv", "runtime.model.live_inv_preserved",
				"runtime.model.discard_then_any_steps", "runtime.model.live_read_model", "runtime.model.live_catch_up",
				"runtime.model.damaged_snapshot_refused_after_rebuild", "runtime.model.same_generation_admits_damaged_snapshot"} {
				if proved[id] != (d.query != "") {
					t.Errorf("%s %s: obligation %s recorded=%v, read models registered=%v", d.name, backend, id, proved[id], d.query != "")
				}
			}
			for _, f := range []string{"domain/" + d.name + ".ts", "application/command_handler.ts", "application/ports/event_store.ts",
				"application/usecases/" + d.useCase + ".ts", "adapters/controllers/" + d.name + "_controller.ts",
				"adapters/presenters/" + d.name + "_presenter.ts", "adapters/gateways/in_memory_event_store.ts", "main.ts",
				"conformance/adapter_conformance.ts"} {
				if _, err := os.Stat(filepath.Join(base, "gen", filepath.FromSlash(f))); err != nil {
					t.Errorf("%s %s: missing %s", d.name, backend, f)
				}
			}
			// ADR-0048: the query side exists exactly when read models are registered
			for _, f := range []string{"application/queries", "application/read_models.ts", "application/ports/read_model_store.ts",
				"adapters/gateways/in_memory_read_model_store.ts", "application/dispatcher.ts", "application/ports/checkpoint_store.ts",
				"adapters/gateways/in_memory_checkpoint_store.ts"} {
				_, err := os.Stat(filepath.Join(base, "gen", filepath.FromSlash(f)))
				if (err == nil) != (d.query != "") {
					t.Errorf("%s %s: %s present=%v, read models registered=%v", d.name, backend, f, err == nil, d.query != "")
				}
			}
			if d.query != "" {
				if _, err := os.Stat(filepath.Join(base, "gen", "application", "queries", d.query+".ts")); err != nil {
					t.Errorf("%s %s: missing query %s", d.name, backend, d.query)
				}
			}
			checkDependencyRule(t, filepath.Join(base, "gen"))
			os.Remove(filepath.Join(base, "gen", "domainc-manifest.json"))
			cfg, _ := os.ReadFile(filepath.Join(data, "tsconfig.json"))
			os.WriteFile(filepath.Join(base, "tsconfig.json"), cfg, 0o644)
			run(t, base, tsc, "-p", filepath.Join(base, "tsconfig.json"))
			outputs["typescript "+backend] = runScenario(t, d.name+" ts "+backend,
				exec.Command("node", filepath.Join(root, "tests", "differential", "cleanarch_runner.mjs"), filepath.Join(base, "dist"), scenario))
		}
		pkg := d.name + "_py"
		args := append([]string{"generate", "--arch", "clean", "--target", "python", "--out", pkg}, d.entry...)
		if code, msg := runCLIHere(t, args...); code != 0 {
			t.Fatalf("%s python: %d\n%s", d.name, code, msg)
		}
		checkDependencyRule(t, filepath.Join(ws, pkg))
		for _, f := range []string{"conformance/__init__.py", "conformance/adapter_conformance.py"} {
			if _, err := os.Stat(filepath.Join(ws, pkg, filepath.FromSlash(f))); err != nil {
				t.Errorf("%s python: missing %s", d.name, f)
			}
		}
		if _, err := exec.LookPath("python3"); err != nil {
			t.Fatal("python3 is required for the clean architecture test (3.9 or later)")
		}
		outputs["python"] = runScenario(t, d.name+" python",
			exec.Command("python3", "-I", filepath.Join(root, "tests", "differential", "cleanarch_runner.py"), ws, pkg, scenario))
		golden := filepath.Join(data, d.name+".expected.jsonl")
		if *update {
			os.WriteFile(golden, []byte(outputs["typescript default"]), 0o644)
		}
		want, _ := os.ReadFile(golden)
		steps := strings.Count(string(want), "\n")
		statuses := []string{`"status":"accepted"`, `"status":"rejected"`, `"status":"conflict"`, `"status":"invalid"`}
		if d.query != "" {
			// queries; the in-memory read model store refuses a stale save
			statuses = append(statuses, `"status":"ok"`, `"readModelsCurrent":true`,
				`{"check":"readModelStore","first":true,"next":true,"stale":false,"stored":"m2"}`)
			// a failed read model update leaves the command accepted (subscription, tricky)
			if d.name != "meter" {
				statuses = append(statuses, `"readModelsCurrent":false`)
			}
			if _, err := os.Stat(filepath.Join(ws, pkg, "application", "queries", d.query+".py")); err != nil {
				t.Errorf("%s python: missing query %s", d.name, d.query)
			}
		}
		for _, status := range statuses {
			if !strings.Contains(string(want), status) {
				t.Errorf("%s: the recorded scenario has no %s step", d.name, status)
			}
		}
		for who, got := range outputs {
			if got != string(want) {
				t.Errorf("%s: %s differs from the recorded view models (%d steps):\n%s", d.name, who, steps, got)
			}
		}
		// regeneration is byte-identical (no time stamps, no ordering noise)
		before, _ := os.ReadFile(filepath.Join(ws, pkg, "domainc-manifest.json"))
		if code, msg := runCLIHere(t, args...); code != 0 {
			t.Fatalf("%s python again: %d\n%s", d.name, code, msg)
		}
		after, _ := os.ReadFile(filepath.Join(ws, pkg, "domainc-manifest.json"))
		if !bytes.Equal(before, after) || len(before) == 0 {
			t.Errorf("%s: regenerating changed the manifest", d.name)
		}
	}
}

// ADR-0047: what `--arch clean` refuses, with nothing written.
func TestCleanArchitectureRefusals(t *testing.T) {
	root := repoRoot(t)
	t.Chdir(t.TempDir())
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	for _, c := range []struct {
		args []string
		want string
	}{
		// pure functions without a decider
		{[]string{"generate", "--entry", "Domain.Account", "--arch", "clean", "--out", "o"}, "no exported definition named `decide`"},
		// a finite state machine
		{[]string{"generate", "--entry", "Domain.Order", "--arch", "clean", "--out", "o"}, "needs a decider"},
		// targets without a layout
		{[]string{"generate", "--entry", "Domain.Bank", "--arch", "clean", "--target", "go", "--out", "o"}, "typescript and python"},
		{[]string{"generate", "--entry", "Domain.Bank", "--arch", "hexagonal", "--out", "o"}, "unknown architecture"},
	} {
		code, msg := runCLIHere(t, c.args...)
		if code != 3 || !strings.Contains(msg, "E_ARCH") || !strings.Contains(msg, c.want) {
			t.Errorf("%v: exit %d, want 3 with E_ARCH and %q:\n%s", c.args, code, c.want, msg)
		}
		if es, _ := os.ReadDir("o"); len(es) != 0 {
			t.Errorf("%v: files were written: %v", c.args, es)
		}
	}
}

// ADR-0048: registrations of read models and queries that `--arch clean`
// refuses (project-side domains over the Meter module), with nothing written.
func TestCleanArchitectureReadModelRefusals(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	for _, f := range []string{"spec", "domainc.toml"} {
		if err := exec.Command("cp", "-R", filepath.Join(root, "tests", "e2e", "testdata", "cleanarch-shapes", f), ws).Run(); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	for _, c := range []struct{ entry, target, want string }{
		{"MeterBadStep", "typescript", "Meter.decide must have the type ReadModel → Event → ReadModel"},
		{"MeterBadQuery", "typescript", "the query Meter.replay must take the read model 'level' as its first parameter"},
		{"MeterUnlisted", "typescript", "Meter.levelOf is registered as a projection or query but is not among the IR definitions"},
	} {
		code, msg := runCLIHere(t, "generate", "--entry", c.entry, "--arch", "clean", "--target", c.target, "--out", "o")
		if code != 3 || !strings.Contains(msg, "E_ARCH") || !strings.Contains(msg, c.want) {
			t.Errorf("%s: exit %d, want 3 with E_ARCH and %q:\n%s", c.entry, code, c.want, msg)
		}
		if es, _ := os.ReadDir("o"); len(es) != 0 {
			t.Errorf("%s: files were written: %v", c.entry, es)
		}
		// without --arch the registration is not used: plain generation works,
		// and makes no claim about the generated procedure (ADR-0049)
		code, msg = runCLIHere(t, "generate", "--entry", c.entry, "--target", c.target, "--out", "plain_"+c.entry)
		if code != 0 || strings.Contains(msg, "runtime.model.") {
			t.Errorf("%s without --arch: %d\n%s", c.entry, code, msg)
		}
	}
}

// ADR-0050: the generated layers against the runtime model. `testgen
// --runtime` runs DomainC.Runtime.exec (the model proved in Lean) on the IR
// evaluator and records, for interleavings of two processes, what the stores
// must contain after every step; the harnesses replay the steps on the
// generated TypeScript and Python (controller, use cases, projector, the
// in-memory stores) and compare. Mutations of the generated code (an
// unconditional write, a catch-up that skips an event) must be detected.
//
// ADR-0060: the test took longer than the heavy threshold (157-197s on macOS
// in CI); it is split by domain: Subscription with every mutation here,
// the other domains in the two tests below.
func TestRuntimeConformance(t *testing.T) {
	runtimeConformance(t, []string{"subscription"}, false)
}

// The same on the example project (Approval: no read models) and on Meter
// (one read model).
func TestRuntimeConformanceApprovalMeter(t *testing.T) {
	runtimeConformance(t, []string{"approval", "meter"}, false)
}

// The same on Tricky (two read models) and Toggle (none); and the entries
// without runtime traces.
func TestRuntimeConformanceTrickyToggle(t *testing.T) {
	runtimeConformance(t, []string{"tricky", "toggle"}, true)
}

// runtimeConformance runs the comparison on the domains named; noTraces: also
// that the entries without a decider have no runtime traces.
func runtimeConformance(t *testing.T, names []string, noTraces bool) {
	root := repoRoot(t)
	data := filepath.Join(root, "tests", "e2e", "testdata", "cleanarch")
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	shapes := filepath.Join("tests", "e2e", "testdata", "cleanarch-shapes")
	tsHarness := filepath.Join(root, "tests", "differential", "runtime_conformance.mjs")
	pyHarness := filepath.Join(root, "tests", "differential", "runtime_conformance.py")
	tsMutants := filepath.Join(root, "tests", "differential", "adapter_mutants.mjs")
	pyMutants := filepath.Join(root, "tests", "differential", "adapter_mutants.py")
	type result struct {
		Ok                      bool
		Traces, Steps, Failures int
		Outcomes                map[string]int
		Checks                  map[string]string
		WithoutCommandIds       string
		DispatcherCheck         string
	}
	parse := func(out []byte) result {
		var r result
		lines := strings.Split(strings.TrimSpace(string(out)), "\n")
		json.Unmarshal([]byte(lines[len(lines)-1]), &r)
		return r
	}
	for _, d := range []struct {
		name    string
		entry   []string
		project string
		models  int // read models registered
		mutate  bool
	}{
		{"subscription", []string{"--entry", "Domain.Subscription"}, "", 1, true},
		{"approval", nil, filepath.Join("examples", "approval"), 0, false},
		{"tricky", []string{"--entry", "Tricky"}, shapes, 2, false},
		{"toggle", []string{"--entry", "Toggle"}, shapes, 0, false},
		{"meter", []string{"--entry", "Meter"}, shapes, 1, false},
	} {
		if !slices.Contains(names, d.name) {
			continue
		}
		ws := t.TempDir()
		if d.project != "" {
			for _, f := range []string{"spec", "domainc.toml"} {
				if err := exec.Command("cp", "-R", filepath.Join(root, d.project, f), ws).Run(); err != nil {
					t.Fatal(err)
				}
			}
		}
		t.Chdir(ws)
		t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
		pkg := d.name + "_py"
		for _, c := range [][]string{
			append([]string{"testgen", "--runtime", "--out", "fixtures"}, d.entry...),
			append([]string{"generate", "--arch", "clean", "--out", "ts/gen"}, d.entry...),
			append([]string{"generate", "--arch", "clean", "--target", "python", "--out", pkg}, d.entry...),
		} {
			if code, msg := runCLIHere(t, c...); code != 0 {
				t.Fatalf("%s %v: %d\n%s", d.name, c, code, msg)
			}
		}
		fixtures := filepath.Join(ws, "fixtures", d.name+".runtime.fixtures.json")
		var fx struct {
			ReadModels        []string       `json:"readModels"`
			Outcomes          map[string]int `json:"outcomes"`
			StaleSavesRefused int            `json:"staleSavesRefused"`
			Traces            []any          `json:"traces"`
		}
		fb, _ := os.ReadFile(fixtures)
		if err := json.Unmarshal(fb, &fx); err != nil {
			t.Fatalf("%s: %v", d.name, err)
		}
		// the traces exercise every outcome of the model, also the two refused writes
		// ... and the faults (ADR-0051): a process crashing, the read model lost
		// ... and a command sent again with its id (ADR-0052)
		for _, o := range []string{"accepted", "rejected", "conflict", "saved", "refused", "crashed", "lost", "duplicate"} {
			if fx.Outcomes[o] == 0 {
				t.Errorf("%s: no %q step in the traces: %v", d.name, o, fx.Outcomes)
			}
		}
		// ... and, with read models, notifications that fit and that do not (ADR-0053)
		if d.models > 0 && (fx.Outcomes["delivered"] == 0 || fx.Outcomes["stale"] == 0) {
			t.Errorf("%s: the traces lack delivered or stale notifications: %v", d.name, fx.Outcomes)
		}
		// ... and rounds of the dispatcher, with and without work (ADR-0055)
		if d.models > 0 && (fx.Outcomes["dispatched"] == 0 || fx.Outcomes["idle"] == 0) {
			t.Errorf("%s: the traces lack dispatcher rounds: %v", d.name, fx.Outcomes)
		}
		// ... and, with read models, damage to them and rebuilds (ADR-0058): in
		// some trace catching up leaves the damage, and the rebuild removes it
		if d.models > 0 {
			if fx.Outcomes["damaged"] == 0 || fx.Outcomes["rebuilt"] == 0 {
				t.Errorf("%s: the traces lack damage or rebuilds: %v", d.name, fx.Outcomes)
			}
			var steps struct {
				Traces []struct {
					Steps []struct {
						Op     string
						Expect struct {
							ReadModels map[string]json.RawMessage `json:"readModels"`
						}
					}
				}
			}
			json.Unmarshal(fb, &steps)
			defeated := 0
			for _, tr := range steps.Traces {
				for k, st := range tr.Steps {
					// the first rebuild of the tail: the step before it is the catch-up attempt
					if st.Op == "rebuild" && k > 0 && tr.Steps[k-1].Op == "save" {
						for name, after := range st.Expect.ReadModels {
							if !bytes.Equal(tr.Steps[k-1].Expect.ReadModels[name], after) {
								defeated++
							}
						}
						break
					}
				}
			}
			if defeated == 0 {
				t.Errorf("%s: in no trace does a rebuild change what catching up left", d.name)
			}
			// ... and saves from a snapshot read before a rebuild (ADR-0059): pending
			// events, at the stored position, refused for the generation alone
			if fx.StaleSavesRefused == 0 {
				t.Errorf("%s: in no trace is a save refused for its generation alone", d.name)
			}
		}
		if len(fx.ReadModels) != d.models || len(fx.Traces) == 0 {
			t.Errorf("%s: %d read models, %d traces", d.name, len(fx.ReadModels), len(fx.Traces))
		}
		os.Remove(filepath.Join(ws, "ts", "gen", "domainc-manifest.json"))
		cfg, _ := os.ReadFile(filepath.Join(data, "tsconfig.json"))
		os.WriteFile(filepath.Join(ws, "ts", "tsconfig.json"), cfg, 0o644)
		run(t, filepath.Join(ws, "ts"), tsc, "-p", filepath.Join(ws, "ts", "tsconfig.json"))
		// subject: a subject of the mutants' module; none: the layout's in-memory stores
		runTS := func(subject ...string) result {
			args := []string{tsHarness, filepath.Join(ws, "ts", "dist"), fixtures}
			if len(subject) > 0 {
				args = append(args, tsMutants, subject[0])
			}
			out, _ := exec.Command("node", args...).Output()
			return parse(out)
		}
		runPy := func(subject ...string) result {
			// compiled bytecode of an earlier (mutated) source must not be reused
			exec.Command("find", filepath.Join(ws, pkg), "-name", "__pycache__", "-prune", "-exec", "rm", "-rf", "{}", ";").Run()
			args := []string{"-I", pyHarness, ws, pkg, fixtures}
			if len(subject) > 0 {
				args = append(args, pyMutants, subject[0])
			}
			out, _ := exec.Command("python3", args...).Output()
			return parse(out)
		}
		// ADR-0056: the kit's checks of the requirements on adapters. On the
		// in-memory stores every check passes, except those that need a
		// storage to reopen, the one no outside check can make, and the
		// optional one of event schema fingerprints (ADR-0062: the in-memory
		// stores keep none).
		wantChecks := map[string]string{"traces": "passed", "eventStore.allOrNothing": "passed", "eventStore.conditionalAppend": "passed",
			"eventStore.versionCountsEvents": "passed", "eventStore.durable": "skipped", "eventStore.commandIds": "passed", "eventStore.refusals": "passed", "eventStore.sagaIds": "passed", "eventStore.changes": "passed",
			"checkpointStore.roundTrip": "passed", "layers.commandIdNeedsSupport": "passed", "eventSchemas.fingerprints": "skipped", "eventSchemas.legacy": "skipped"}
		if d.models > 0 {
			wantChecks["layers.dispatcher"] = "passed"
			wantChecks["layers.rebuild"] = "passed"
			wantChecks["readModelStore.damageDetected"] = "skipped"
			for _, name := range fx.ReadModels {
				wantChecks["readModelStore."+name+".conditionalSave"] = "passed"
				wantChecks["readModelStore."+name+".durable"] = "skipped"
				wantChecks["readModelStore."+name+".generation"] = "passed"
				wantChecks["readModelStore."+name+".discard"] = "passed"
			}
		} else {
			wantChecks["checkpointStore.roundTrip"] = "skipped"
		}
		for who, r := range map[string]result{"typescript": runTS(), "python": runPy()} {
			if !r.Ok || !reflect.DeepEqual(r.Checks, wantChecks) {
				t.Errorf("%s %s: the kit's checks on the in-memory stores: ok=%v %v, want %v", d.name, who, r.Ok, r.Checks, wantChecks)
			}
			if r.Failures != 0 || r.Steps == 0 || r.Traces != len(fx.Traces) ||
				r.Outcomes["accepted"] != fx.Outcomes["accepted"] || r.Outcomes["conflict"] != fx.Outcomes["conflict"] || r.Outcomes["rejected"] != fx.Outcomes["rejected"] ||
				r.Outcomes["duplicate"] != fx.Outcomes["duplicate"] || r.WithoutCommandIds != "refused with an id, works without" ||
				r.Outcomes["delivered"] != fx.Outcomes["delivered"] || r.Outcomes["stale"] != fx.Outcomes["stale"] ||
				r.Outcomes["dispatched"] != fx.Outcomes["dispatched"] || r.Outcomes["idle"] != fx.Outcomes["idle"] ||
				(d.models > 0 && r.DispatcherCheck != "ok") {
				t.Errorf("%s %s does not follow the runtime model: %+v (model outcomes %v)", d.name, who, r, fx.Outcomes)
			}
		}
		if !d.mutate {
			continue
		}
		// the comparison notices generated code that leaves the model
		mutations := []struct {
			file, from, to string
			lang           string
		}{
			{"ts/dist/adapters/gateways/in_memory_event_store.js", "current.length !== expectedVersion", "false", "typescript"},
			{"ts/dist/adapters/gateways/in_memory_read_model_store.js", "!== expectedPosition", "!== expectedPosition && false", "typescript"},
			{"ts/dist/application/read_models.js", "events.slice(snapshot.position)", "events.slice(snapshot.position + 1)", "typescript"},
			{pkg + "/adapters/gateways/in_memory_event_store.py", "!= expected_version:", "!= expected_version and False:", "python"},
			{pkg + "/adapters/gateways/in_memory_read_model_store.py", "!= expected_position:", "!= expected_position and False:", "python"},
			{pkg + "/application/read_models.py", "[snapshot.position :]", "[snapshot.position + 1 :]", "python"},
			// a notification applied without checking the read model's position (twice, or out of order)
			{"ts/dist/application/read_models.js", "attempt === 0 && snapshot.position === fromVersion", "attempt === 0", "typescript"},
			{pkg + "/application/read_models.py", "if attempt == 0 and snapshot.position == from_version:", "if attempt == 0:", "python"},
			// a dispatcher that moves its checkpoint past an aggregate it could not bring up to date
			{"ts/dist/application/dispatcher.js", "if (!ok) {", "if (false) {", "typescript"},
			{pkg + "/application/dispatcher.py", "                if not ok:", "                if False:", "python"},
			// an event store that does not list an append: the dispatcher never sees it
			{"ts/dist/adapters/gateways/in_memory_event_store.js", "this.log.push(aggregateId);", ";", "typescript"},
			{pkg + "/adapters/gateways/in_memory_event_store.py", "self._log.append(aggregate_id)", "pass", "python"},
			// a store that does not record command ids applies a re-sent command again
			{"ts/dist/adapters/gateways/in_memory_event_store.js", "ofAggregate.set(commandId, [...events]);", ";", "typescript"},
			{pkg + "/adapters/gateways/in_memory_event_store.py", "self._commands[(aggregate_id, command_id)] = tuple(events)", "pass", "python"},
			// a lost read model must be rebuilt from the initial model, not from a remembered one
			{"ts/dist/adapters/gateways/in_memory_read_model_store.js", "?.position ?? 0) !== expectedPosition", "?.position ?? 1) !== expectedPosition", "typescript"},
			{pkg + "/adapters/gateways/in_memory_read_model_store.py", "(0 if current is None else current.position)", "(1 if current is None else current.position)", "python"},
			// ADR-0058: a rebuild that does not discard what is stored is a catch-up: the damage stays
			{"ts/dist/application/read_models.js", "await discard(aggregateId);", ";", "typescript"},
			{pkg + "/application/read_models.py", "            discard(aggregate_id)", "            pass", "python"},
			// ADR-0059: a store that does not compare the generation saves what was read before a rebuild
			{"ts/dist/adapters/gateways/in_memory_read_model_store.js", "!== expectedGeneration", "!== expectedGeneration && false", "typescript"},
			{pkg + "/adapters/gateways/in_memory_read_model_store.py", "!= expected_generation:", "!= expected_generation and False:", "python"},
			// ... and so does a discard that starts no generation
			{"ts/dist/adapters/gateways/in_memory_read_model_store.js", "this.generations.set(aggregateId, (this.generations.get(aggregateId) ?? 0) + 1);", ";", "typescript"},
			{pkg + "/adapters/gateways/in_memory_read_model_store.py", "self._generations[aggregate_id] = self._generations.get(aggregate_id, 0) + 1", "pass", "python"},
			// ... and a projector that does not pass on the generation it read (after a discard nothing is saved)
			{"ts/dist/application/read_models.js", "store.save(aggregateId, stored.generation,", "store.save(aggregateId, 0,", "typescript"},
			{pkg + "/application/read_models.py", "store.save(aggregate_id, stored.generation,", "store.save(aggregate_id, 0,", "python"},
		}
		for _, mu := range mutations {
			p := filepath.Join(ws, filepath.FromSlash(mu.file))
			orig, _ := os.ReadFile(p)
			mutated := bytes.Replace(orig, []byte(mu.from), []byte(mu.to), 1)
			if bytes.Equal(orig, mutated) {
				t.Fatalf("mutation of %s did not apply (%q not found)", mu.file, mu.from)
			}
			os.WriteFile(p, mutated, 0o644)
			var r result
			if mu.lang == "typescript" {
				r = runTS()
			} else {
				r = runPy()
			}
			os.WriteFile(p, orig, 0o644)
			if r.Failures == 0 && r.DispatcherCheck == "ok" {
				t.Errorf("%s: %q -> %q was not detected: %+v", mu.file, mu.from, mu.to, r)
			}
		}
		if r := runPy(); r.Failures != 0 {
			t.Errorf("python after restoring the sources: %+v", r)
		}
		// ADR-0056: an adapter that breaks a requirement fails the check of
		// that requirement (the mutants wrap the in-memory stores; see
		// adapter_mutants). With a storage to reopen, the durability checks
		// run and pass.
		for _, lang := range []string{"typescript", "python"} {
			runSubject := runTS
			if lang == "python" {
				runSubject = runPy
			}
			if r := runSubject("soundReopen"); !r.Ok || r.Checks["eventStore.durable"] != "passed" || r.Checks["readModelStore.billing.durable"] != "passed" {
				t.Errorf("%s: sound stores that can be reopened: %+v", lang, r)
			}
			for _, mu := range []struct{ subject, check string }{
				// event store: all or nothing
				{"tornCommandId", "eventStore.allOrNothing"},
				{"tornAppend", "eventStore.allOrNothing"},
				// event store: check and write are one step
				{"racyAppend", "eventStore.conditionalAppend"},
				// event store: the version is the number of events
				{"versionCountsAppends", "eventStore.versionCountsEvents"},
				// event store: what is stored is not lost
				{"forgetsOnReopen", "eventStore.durable"},
				// event store: command ids (ADR-0052), the list of changes (ADR-0055)
				{"forgetsCommandIds", "eventStore.commandIds"},
				{"commandIdsAcrossAggregates", "eventStore.commandIds"},
				{"listsRefusedAppends", "eventStore.changes"},
				{"changesNotAfter", "eventStore.changes"},
				// read model store: conditional save, model and position together
				{"unconditionalSave", "readModelStore.billing.conditionalSave"},
				{"racySave", "readModelStore.billing.conditionalSave"},
				{"positionApart", "readModelStore.billing.conditionalSave"},
				{"forgetsOnReopen", "readModelStore.billing.durable"},
				// read model store: discard (to rebuild a damaged read model, ADR-0058)
				{"discardKeepsSnapshot", "readModelStore.billing.discard"},
				{"withoutDiscard", "traces"},
				// read model store: generations (ADR-0059). A store that ignores them
				// also leaves the model in the traces and under the generated rebuild.
				{"ignoresGeneration", "readModelStore.billing.generation"},
				{"ignoresGeneration", "traces"},
				{"ignoresGeneration", "layers.rebuild"},
				{"discardKeepsGeneration", "readModelStore.billing.generation"},
				{"discardKeepsGeneration", "traces"},
				{"noGenerationWithoutSnapshot", "readModelStore.billing.generation"},
				{"oneCheckpointForAll", "checkpointStore.roundTrip"},
				// a store without command ids cannot run the traces: said, not skipped
				{"withoutCommandIds", "traces"},
			} {
				if r := runSubject(mu.subject); r.Ok || r.Checks[mu.check] != "failed" {
					t.Errorf("%s: the adapter %s was not caught by %s: %+v", lang, mu.subject, mu.check, r)
				}
			}
			// what only concurrent writers show is not in the traces: the direct checks find it
			for _, subject := range []string{"racyAppend", "racySave"} {
				if r := runSubject(subject); r.Checks["traces"] != "passed" {
					t.Errorf("%s: %s is expected to pass the traces (they are sequential): %+v", lang, subject, r)
				}
			}
		}
	}
	if !noTraces {
		return
	}
	// a finite state machine, or pure functions without a decider, has no runtime traces
	t.Chdir(t.TempDir())
	for _, entry := range []string{"Domain.Order", "Domain.Account"} {
		if code, msg := runCLIHere(t, "testgen", "--entry", entry, "--runtime", "--out", "fx"); code != 3 || !strings.Contains(msg, "E_ARCH") {
			t.Errorf("testgen --runtime %s: %d %s", entry, code, msg)
		}
	}
}
