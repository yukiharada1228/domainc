//go:build e2e

// End-to-end tests against the real Lean worker, tsc and node.
// Run: (cd compiler && lake build) && (cd tests/ts && npm ci) && go test -tags e2e ./tests/e2e
package e2e

import (
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"testing"

	"github.com/yukiharada1228/domainc/internal/cli"
	"github.com/yukiharada1228/domainc/internal/protocol"
	"github.com/yukiharada1228/domainc/internal/runner"
	"github.com/yukiharada1228/domainc/internal/toolchain"
)

var update = flag.Bool("update", false, "rewrite golden files")

func repoRoot(t *testing.T) string {
	_, f, _, _ := runtime.Caller(0)
	return filepath.Clean(filepath.Join(filepath.Dir(f), "..", ".."))
}

func generate(t *testing.T, dir, entry, out string) (int, string) {
	t.Helper()
	t.Chdir(dir)
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(repoRoot(t), "compiler"))
	code := a.Run(context.Background(), []string{"generate", "--entry", entry, "--target", "typescript", "--out", out})
	return code, o.String() + e.String()
}

type row struct {
	State   string            `json:"state"`
	Command string            `json:"command"`
	Result  map[string]string `json:"result"`
}

func workerTable(t *testing.T) []row {
	tc, err := toolchain.Locate(filepath.Join(repoRoot(t), "compiler"))
	if err != nil {
		t.Fatal(err)
	}
	res, err := runner.Run(context.Background(), runner.Config{WorkerPath: tc.WorkerPath, Dir: tc.CompilerDir},
		protocol.Request{Version: 1, ID: "t", Method: "table", Params: map[string]any{"entry": "Domain.Order"}})
	if err != nil {
		t.Fatal(err)
	}
	if res.Response.Status != "ok" || res.Response.Verification.Model != "verified" {
		t.Fatalf("table: %+v", res.Response)
	}
	var rows []row
	if err := json.Unmarshal(res.Response.Result, &rows); err != nil {
		t.Fatal(err)
	}
	return rows
}

func run(t *testing.T, dir string, name string, args ...string) []byte {
	t.Helper()
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	var e bytes.Buffer
	cmd.Stderr = &e
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("%s %v: %v\n%s%s", name, args, err, out, e.String())
	}
	return out
}

func TestOrderEndToEnd(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	code, log := generate(t, ws, "Domain.Order", "gen")
	if code != 0 {
		t.Fatalf("generate exit %d\n%s", code, log)
	}
	gen := filepath.Join(ws, "gen")

	// 1. Golden: TS, Mermaid and manifest are byte-stable.
	for _, f := range []string{"order.ts", "order.mmd", "domainc-manifest.json"} {
		got, err := os.ReadFile(filepath.Join(gen, f))
		if err != nil {
			t.Fatal(err)
		}
		gp := filepath.Join(root, "tests", "golden", "order", f)
		if *update {
			os.WriteFile(gp, got, 0o644)
			continue
		}
		want, err := os.ReadFile(gp)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, want) {
			t.Errorf("golden mismatch for %s (run with -update after review)", f)
		}
	}

	// 2. Manifest records honest verification status.
	var m struct {
		Verification protocol.Verification `json:"verification"`
	}
	b, _ := os.ReadFile(filepath.Join(gen, "domainc-manifest.json"))
	json.Unmarshal(b, &m)
	want := protocol.Verification{Model: "verified", IR: "not_verified", Backend: "not_verified", Emission: "not_verified"}
	if m.Verification != want {
		t.Errorf("verification = %+v", m.Verification)
	}

	// 3. Regeneration is byte-identical.
	snap := map[string][]byte{}
	for _, f := range []string{"order.ts", "order.mmd", "domainc-manifest.json"} {
		snap[f], _ = os.ReadFile(filepath.Join(gen, f))
	}
	if code, log := generate(t, ws, "Domain.Order", "gen"); code != 0 {
		t.Fatalf("regenerate exit %d\n%s", code, log)
	}
	for f, before := range snap {
		after, _ := os.ReadFile(filepath.Join(gen, f))
		if !bytes.Equal(before, after) {
			t.Errorf("%s changed on regeneration", f)
		}
	}

	// 4. No imports / external runtime dependencies in generated TS.
	if bytes.Contains(snap["order.ts"], []byte("import ")) || bytes.Contains(snap["order.ts"], []byte("require(")) {
		t.Error("generated TS has imports")
	}

	// 5. tsc --strict (pinned TypeScript) and compile to JS.
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")

	// 6. Differential: Lean evaluation vs. real JS execution on all pairs.
	out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "order_harness.mjs"), filepath.Join(ws, "js", "order.js"))
	var jsRows []row
	if err := json.Unmarshal(out, &jsRows); err != nil {
		t.Fatal(err)
	}
	leanRows := workerTable(t)
	if len(leanRows) != 20 || len(jsRows) != 20 {
		t.Fatalf("rows: lean=%d js=%d, want 20", len(leanRows), len(jsRows))
	}
	if !reflect.DeepEqual(leanRows, jsRows) {
		t.Errorf("differential mismatch\nlean=%v\njs=%v", leanRows, jsRows)
	}

	// 7. Independent hand-written acceptance: exactly these 6 successes.
	wantOK := map[[2]string]string{
		{"draft", "submit"}: "submitted", {"submitted", "approve"}: "approved",
		{"approved", "ship"}: "shipped", {"draft", "cancel"}: "cancelled",
		{"submitted", "cancel"}: "cancelled", {"approved", "cancel"}: "cancelled",
	}
	okN, errN := 0, 0
	for _, r := range jsRows {
		k := [2]string{r.State, r.Command}
		if s, isOK := r.Result["ok"]; isOK {
			okN++
			if wantOK[k] != s {
				t.Errorf("unexpected success %v -> %s", k, s)
			}
		} else {
			errN++
			if _, w := wantOK[k]; w || r.Result["error"] != "invalidTransition" {
				t.Errorf("unexpected failure %v: %v", k, r.Result)
			}
		}
	}
	if okN != 6 || errN != 14 {
		t.Errorf("ok=%d err=%d, want 6/14", okN, errN)
	}
	for _, r := range jsRows {
		if r.State == "shipped" && r.Command == "cancel" && r.Result["error"] != "invalidTransition" {
			t.Error("shipped/cancel must fail")
		}
	}
}

// Negative fixtures are only in the test worker (domainc-worker-test).
func TestProofFailureRefusesGenerationAndKeepsOutputs(t *testing.T) {
	t.Setenv("DOMAINC_WORKER_NAME", "domainc-worker-test")
	cases := []struct{ entry, want, stem string }{
		{"Test.SorryOrder", "sorryAx", "sorry_order"},
		{"Test.MissingProof", "E_PROOF_MISSING", "missing"},
		{"Test.OverrideOrder", "E_COMPILED_OVERRIDE", "override"},
	}
	for _, c := range cases {
		ws := t.TempDir()
		if code, log := generate(t, ws, "Domain.Order", "gen"); code != 0 {
			t.Fatalf("exit %d\n%s", code, log)
		}
		before, _ := os.ReadFile(filepath.Join(ws, "gen", "order.ts"))
		beforeM, _ := os.ReadFile(filepath.Join(ws, "gen", "domainc-manifest.json"))
		code, log := generate(t, ws, c.entry, "gen")
		if code != protocol.ExitProof {
			t.Fatalf("%s: exit %d, want %d\n%s", c.entry, code, protocol.ExitProof, log)
		}
		if !bytes.Contains([]byte(log), []byte(c.want)) {
			t.Errorf("%s: diagnostic should mention %s:\n%s", c.entry, c.want, log)
		}
		if _, err := os.Stat(filepath.Join(ws, "gen", c.stem+".ts")); err == nil {
			t.Errorf("%s.ts must not be generated", c.stem)
		}
		after, _ := os.ReadFile(filepath.Join(ws, "gen", "order.ts"))
		afterM, _ := os.ReadFile(filepath.Join(ws, "gen", "domainc-manifest.json"))
		if !bytes.Equal(before, after) || !bytes.Equal(beforeM, afterM) {
			t.Errorf("%s: existing output modified", c.entry)
		}
	}
}

func TestProductionWorkerHasNoTestFixtures(t *testing.T) {
	ws := t.TempDir()
	if code, _ := generate(t, ws, "Test.SorryOrder", "gen"); code != protocol.ExitInput {
		t.Errorf("production worker accepted a test fixture (exit %d)", code)
	}
}

func TestUnknownEntryAndTarget(t *testing.T) {
	ws := t.TempDir()
	if code, _ := generate(t, ws, "Nope", "gen"); code != protocol.ExitInput {
		t.Errorf("unknown entry exit %d", code)
	}
	t.Chdir(ws)
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(repoRoot(t), "compiler"))
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Order", "--target", "rust", "--out", "g"}); code != protocol.ExitUnsupported {
		t.Errorf("rust target exit %d", code)
	}
}

func strconvQuote(s string) string {
	b, _ := json.Marshal(s)
	return string(b)
}

func TestLoweringRejectsRecursionWithPosition(t *testing.T) {
	t.Setenv("DOMAINC_WORKER_NAME", "domainc-worker-test")
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(repoRoot(t), "compiler"))
	t.Chdir(t.TempDir())
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	code := a.Run(context.Background(), []string{"check", "--entry", "Test.RecursiveOrder"})
	if code != protocol.ExitUnsupported {
		t.Fatalf("exit %d, want %d\n%s%s", code, protocol.ExitUnsupported, o.String(), e.String())
	}
	if !bytes.Contains(e.Bytes(), []byte("Tests.Fixtures.RecursiveOrder:5:0")) || !bytes.Contains(e.Bytes(), []byte("recursion is not supported")) {
		t.Errorf("missing positioned diagnostic:\n%s", e.String())
	}
	o.Reset()
	e.Reset()
	if code := a.Run(context.Background(), []string{"check", "--entry", "Test.LowerOk"}); code != 0 {
		t.Errorf("Test.LowerOk exit %d\n%s", code, e.String())
	}
}
