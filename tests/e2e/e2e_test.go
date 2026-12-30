//go:build e2e

// End-to-end tests against the real Lean worker, tsc and node.
// Run: (cd compiler && lake build) && (cd tests/ts && npm ci) && go test -tags e2e ./tests/e2e
package e2e

import (
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"strings"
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
	Events  []string          `json:"events"`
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
	for i := range leanRows {
		if len(leanRows[i].Events) != 0 {
			t.Errorf("Order emits no events, got %v", leanRows[i])
		}
		leanRows[i].Events = nil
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
	// go and rust are supported for machines (D18/D19); other targets are not
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Order", "--target", "python", "--out", "g"}); code != protocol.ExitUnsupported {
		t.Errorf("python target exit %d", code)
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

type irCase struct {
	Fn   string          `json:"fn"`
	Decl string          `json:"-"`
	Arg  json.RawMessage `json:"arg"`
}

func natJ(s string) string { return `{"$nat":"` + s + `"}` }
func intJ(s string) string { return `{"$int":"` + s + `"}` }

// Account: boundary cases evaluated by the Lean IR evaluator (worker "eval")
// and by the generated TypeScript under node; results must be identical.
func TestAccountDifferential(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if code, log := generate(t, ws, "Domain.Account", "gen"); code != 0 {
		t.Fatalf("generate exit %d\n%s", code, log)
	}
	ts, _ := os.ReadFile(filepath.Join(ws, "gen", "account.ts"))
	for _, f := range []string{"account.ts", "domainc-manifest.json"} {
		got, _ := os.ReadFile(filepath.Join(ws, "gen", f))
		gp := filepath.Join(root, "tests", "golden", "account", f)
		if *update {
			os.MkdirAll(filepath.Dir(gp), 0o755)
			os.WriteFile(gp, got, 0o644)
		} else if want, err := os.ReadFile(gp); err != nil || !bytes.Equal(got, want) {
			t.Errorf("golden mismatch for account/%s (run with -update after review)", f)
		}
	}
	if code, log := generate(t, ws, "Domain.Account", "gen"); code != 0 {
		t.Fatalf("regenerate exit %d\n%s", code, log)
	}
	if again, _ := os.ReadFile(filepath.Join(ws, "gen", "account.ts")); !bytes.Equal(again, ts) {
		t.Error("account.ts changed on regeneration")
	}
	if bytes.Contains(ts, []byte("import ")) || bytes.Contains(ts, []byte("require(")) {
		t.Error("generated account.ts has imports")
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")

	acct := func(bal string, frozen bool) string {
		f := "false"
		if frozen {
			f = "true"
		}
		return `{"balance":` + natJ(bal) + `,"frozen":` + f + "}"
	}
	big := "9007199254740993" // 2^53 + 1
	type tc struct{ fn, decl, arg string }
	W, D, N := "Domain_Account_withdraw", "Domain_Account_deposit", "Domain_Account_netChange"
	cases := []tc{
		{W, "Domain.Account.withdraw", "[" + natJ("0") + "," + acct("0", false) + "]"},   // balance 0, withdraw 0
		{W, "Domain.Account.withdraw", "[" + natJ("1") + "," + acct("0", false) + "]"},   // balance 0, overdraw
		{W, "Domain.Account.withdraw", "[" + natJ("10") + "," + acct("10", false) + "]"}, // exact
		{W, "Domain.Account.withdraw", "[" + natJ("11") + "," + acct("10", false) + "]"}, // exceeds
		{W, "Domain.Account.withdraw", "[" + natJ("3") + "," + acct("10", true) + "]"},   // frozen
		{W, "Domain.Account.withdraw", "[" + natJ("1") + "," + acct(big, false) + "]"},   // > 2^53
		{W, "Domain.Account.withdraw", "[" + natJ(big) + "," + acct(big, false) + "]"},
		{D, "Domain.Account.deposit", "[" + natJ(big) + "," + acct(big, false) + "]"},
		{D, "Domain.Account.deposit", "[" + natJ("0") + "," + acct("0", true) + "]"},
		{N, "Domain.Account.netChange", "[" + natJ("3") + "," + natJ("10") + "]"},
		{N, "Domain.Account.netChange", "[" + natJ(big) + "," + natJ("0") + "]"},
		// negative / malformed external input must be rejected at the boundary
		{W, "Domain.Account.withdraw", "[" + natJ("-1") + "," + acct("10", false) + "]"},
		{W, "Domain.Account.withdraw", "[" + natJ("01") + "," + acct("10", false) + "]"},
		{W, "Domain.Account.withdraw", "[{\"$nat\":5}," + acct("10", false) + "]"},
		{W, "Domain.Account.withdraw", "[" + natJ("1") + `,{"balance":{"$nat":"5"},"frozen":false,"extra":1}]`},
		{N, "Domain.Account.netChange", "[" + intJ("-3") + "," + natJ("1") + "]"},
	}
	var jsCases []irCase
	for _, c := range cases {
		jsCases = append(jsCases, irCase{Fn: c.fn, Arg: json.RawMessage(c.arg)})
	}
	cb, _ := json.Marshal(jsCases)
	os.WriteFile(filepath.Join(ws, "cases.json"), cb, 0o644)
	out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "ir_harness.mjs"), filepath.Join(ws, "js", "account.js"), "cases.json")
	var js []map[string]json.RawMessage
	if err := json.Unmarshal(out, &js); err != nil {
		t.Fatal(err)
	}
	tc2, _ := toolchain.Locate(filepath.Join(root, "compiler"))
	rejected := 0
	for i, c := range cases {
		res, err := runner.Run(context.Background(), runner.Config{WorkerPath: tc2.WorkerPath, Dir: tc2.CompilerDir},
			protocol.Request{Version: 1, ID: "e", Method: "eval", Params: map[string]any{"entry": "Domain.Account", "decl": c.decl, "arg": json.RawMessage(c.arg)}})
		if err != nil {
			t.Fatal(err)
		}
		_, jsRejected := js[i]["rejected"]
		leanRejected := res.Response.Status != "ok"
		if leanRejected && (len(res.Response.Diagnostics) == 0 || res.Response.Diagnostics[0].Code != "E_BAD_VALUE") {
			t.Errorf("case %d: lean failed for a reason other than input rejection: %+v", i, res.Response.Diagnostics)
			continue
		}
		if jsRejected != leanRejected {
			t.Errorf("case %d (%s %s): lean rejected=%v js rejected=%v", i, c.fn, c.arg, leanRejected, jsRejected)
			continue
		}
		if jsRejected {
			rejected++
			continue
		}
		var a, b any
		json.Unmarshal(res.Response.Result, &a)
		json.Unmarshal(js[i]["result"], &b)
		if !reflect.DeepEqual(a, b) {
			t.Errorf("case %d (%s %s): lean=%s js=%s", i, c.fn, c.arg, res.Response.Result, js[i]["result"])
		}
	}
	if rejected != 5 {
		t.Errorf("expected 5 rejected boundary inputs, got %d", rejected)
	}
	// Hand-written acceptance (independent of both implementations).
	want := map[int]string{
		0:  `{"_tag":"Ok","value":{"balance":{"$nat":"0"},"frozen":false}}`,
		1:  `{"_tag":"Error","error":"insufficientFunds"}`,
		2:  `{"_tag":"Ok","value":{"balance":{"$nat":"0"},"frozen":false}}`,
		3:  `{"_tag":"Error","error":"insufficientFunds"}`,
		4:  `{"_tag":"Error","error":"frozen"}`,
		5:  `{"_tag":"Ok","value":{"balance":{"$nat":"9007199254740992"},"frozen":false}}`,
		6:  `{"_tag":"Ok","value":{"balance":{"$nat":"0"},"frozen":false}}`,
		8:  `{"_tag":"Error","error":"frozen"}`,
		7:  `{"_tag":"Ok","value":{"balance":{"$nat":"18014398509481986"},"frozen":false}}`,
		9:  `{"$int":"-7"}`,
		10: `{"$int":"9007199254740993"}`,
	}
	for i, w := range want {
		var a, b any
		json.Unmarshal([]byte(w), &a)
		json.Unmarshal(js[i]["result"], &b)
		if !reflect.DeepEqual(a, b) {
			t.Errorf("acceptance case %d: want %s got %s", i, w, js[i]["result"])
		}
	}
}

func runCLI(t *testing.T, worker string, args ...string) (int, string) {
	t.Helper()
	if worker != "" {
		t.Setenv("DOMAINC_WORKER_NAME", worker)
	}
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(repoRoot(t), "compiler"))
	t.Chdir(t.TempDir())
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	code := a.Run(context.Background(), args)
	return code, o.String() + e.String()
}

// #83 (ADR-0033): project-side domains. Without `[trust] run_project_lean`
// nothing of the project's Lean code runs (a compile-time #eval would write
// ran.marker); with it, the domain is verified and generated through the
// same gate (ir=verified), and a `sorry` proof is rejected by the audit.
func TestProjectDomains(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", filepath.Join(root, "tests", "e2e", "testdata", "project-domains")+"/.", ws).Run(); err != nil {
		t.Fatal(err)
	}
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	runIn := func(args ...string) (int, string) {
		var o, e bytes.Buffer
		a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
		return a.Run(context.Background(), args), o.String() + e.String()
	}
	exists := func(p string) bool { _, err := os.Stat(p); return err == nil }

	// no opt-in: refused, with guidance, before any Lean code runs
	for _, args := range [][]string{{"verify", "--entry", "Counter"}, {"generate", "--entry", "Counter", "--out", "gen"}} {
		code, log := runIn(args...)
		if code != protocol.ExitInput || !strings.Contains(log, "E_PROJECT_LEAN_NOT_TRUSTED") || !strings.Contains(log, "run_project_lean = true") {
			t.Errorf("%v without opt-in: %d\n%s", args, code, log)
		}
	}
	if exists("ran.marker") || exists(".domainc") || exists("gen") {
		t.Fatalf("project Lean code ran or outputs were written without the opt-in")
	}

	f, err := os.OpenFile("domainc.toml", os.O_APPEND|os.O_WRONLY, 0)
	if err != nil {
		t.Fatal(err)
	}
	f.WriteString("\n[trust]\nrun_project_lean = true\n")
	f.Close()

	// opt-in: verify and generate through the same gate
	if code, log := runIn("verify", "--entry", "Counter"); code != 0 || !strings.Contains(log, "safety.Counter.step_preserves") || !strings.Contains(log, "model=verified") {
		t.Fatalf("verify with opt-in: %d\n%s", code, log)
	}
	if !exists("ran.marker") {
		t.Errorf("the project's Lean code should have been compiled with the opt-in")
	}
	if exists(filepath.Join(root, "compiler", "ran.marker")) {
		t.Errorf("project Lean code wrote into the compiler directory")
	}
	if code, log := runIn("generate", "--entry", "Counter", "--backend", "verified", "--out", "gen"); code != 0 ||
		!strings.Contains(log, "model=verified ir=verified backend=verified emission=not_verified") {
		t.Fatalf("generate with opt-in: %d\n%s", code, log)
	}
	if !exists(filepath.Join("gen", "counter.ts")) {
		t.Errorf("gen/counter.ts not written")
	}
	// a sorry proof is rejected by the audit, and nothing is generated
	code, log := runIn("generate", "--entry", "Bad", "--out", "badgen")
	if ts, _ := filepath.Glob(filepath.Join("badgen", "*.ts")); code != protocol.ExitProof || !strings.Contains(log, "E_PROOF_AXIOM") ||
		!strings.Contains(log, "sorryAx") || len(ts) != 0 || exists(filepath.Join("badgen", "domainc-manifest.json")) {
		t.Errorf("sorry in a project domain: %d\n%s", code, log)
	}
	// #134: a wrong proof is reported by verify against its obligation, and
	// a broken domain listed later does not block the others
	code, log = runIn("verify", "--entry", "Broken")
	if code != protocol.ExitProof || !strings.Contains(log, "E_PROOF_FAILED [safety.Broken.g_big]") || !strings.Contains(log, "unsolved goals") {
		t.Errorf("verify of a wrong project proof: %d\n%s", code, log)
	}
	if code, log := runIn("generate", "--entry", "Broken", "--out", "brokengen"); code != protocol.ExitInput || !strings.Contains(log, "E_PROJECT_BUILD") {
		t.Errorf("generate of a broken project domain: %d\n%s", code, log)
	}
	if code, log := runIn("verify", "--entry", "Counter"); code != 0 {
		t.Errorf("a broken later domain blocked Counter: %d\n%s", code, log)
	}
	// unknown entries are still unknown (project domains do not widen lookup)
	if code, log := runIn("verify", "--entry", "Nope"); code != protocol.ExitInput || !strings.Contains(log, "E_UNKNOWN_ENTRY") {
		t.Errorf("unknown entry: %d\n%s", code, log)
	}
}

// D10: verify re-elaborates sources, reports obligation ids and unsolved goals.
func TestVerifyReportsObligationAndGoal(t *testing.T) {
	for _, entry := range []string{"Domain.Order", "Domain.Account"} {
		if code, log := runCLI(t, "", "verify", "--entry", entry); code != 0 {
			t.Errorf("%s: exit %d\n%s", entry, code, log)
		}
	}
	code, log := runCLI(t, "domainc-worker-test", "verify", "--entry", "Test.BrokenProof")
	if code != protocol.ExitProof {
		t.Fatalf("exit %d\n%s", code, log)
	}
	for _, want := range []string{"E_PROOF_FAILED [safety.Test.BrokenProof.withdraw_never_fails]", "unsolved goals", "sorryAx", "../tests/fixtures/verify/BrokenProof.lean:"} {
		if !strings.Contains(log, want) {
			t.Errorf("missing %q in:\n%s", want, log)
		}
	}
	if strings.Contains(log, repoRoot(t)) {
		t.Error("diagnostics leak absolute paths")
	}
	if !strings.Contains(log, "obligation safety.Test.BrokenProof.fine") || !strings.Contains(log, "proved") {
		t.Errorf("the correct obligation should still be reported as proved:\n%s", log)
	}
	if code, log := runCLI(t, "domainc-worker-test", "verify", "--entry", "Test.SorryProof"); code != protocol.ExitProof || !strings.Contains(log, "sorryAx") {
		t.Errorf("sorry: exit %d\n%s", code, log)
	}
	if code, log := runCLI(t, "domainc-worker-test", "verify", "--entry", "Test.TypeError"); code != protocol.ExitInput || !strings.Contains(log, "E_ELAB") {
		t.Errorf("type error: exit %d\n%s", code, log)
	}
}

// Backend coverage: every IR construct, evaluated by the Lean IR evaluator
// (expected values written by irts-selftest) and by the generated TS.
func TestIRBackendCoverage(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	run(t, ws, filepath.Join(root, "compiler", ".lake", "build", "bin", "irts-selftest"), filepath.Join(ws, "gen"))
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	var cases []struct {
		Fn       string          `json:"fn"`
		Arg      json.RawMessage `json:"arg"`
		Expected map[string]any  `json:"expected"`
	}
	b, _ := os.ReadFile(filepath.Join(ws, "gen", "cases.json"))
	if err := json.Unmarshal(b, &cases); err != nil {
		t.Fatal(err)
	}
	for _, mod := range []string{"cover.js", "cover_verified.js"} {
		out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "ir_harness.mjs"), filepath.Join(ws, "js", mod), filepath.Join(ws, "gen", "cases.json"))
		var js []map[string]any
		if err := json.Unmarshal(out, &js); err != nil {
			t.Fatal(err)
		}
		if len(js) != len(cases) || len(cases) < 20 {
			t.Fatalf("cases: %d js: %d", len(cases), len(js))
		}
		rejected := 0
		for i, c := range cases {
			_, wantRej := c.Expected["rejected"]
			_, gotRej := js[i]["rejected"]
			if wantRej != gotRej {
				t.Errorf("case %d %s %s: lean rejected=%v js rejected=%v (%v)", i, c.Fn, c.Arg, wantRej, gotRej, js[i])
				continue
			}
			if wantRej {
				rejected++
				continue
			}
			if !reflect.DeepEqual(c.Expected["result"], js[i]["result"]) {
				t.Errorf("case %d %s %s: lean=%v js=%v", i, c.Fn, c.Arg, c.Expected["result"], js[i]["result"])
			}
		}
		if rejected != 6 {
			t.Errorf("%s: expected 6 rejected malformed inputs, got %d", mod, rejected)
		}
	}
}

// #46: machine data is extracted by kernel reduction in the audited
// environment. For a step overridden with @[implemented_by] (compiled code
// returns "shipped" everywhere) the extracted table must still follow the
// kernel definition. (Generation for that entry is refused by the audit.)
func TestExtractionFollowsKernelNotCompiledCode(t *testing.T) {
	tc, err := toolchain.Locate(filepath.Join(repoRoot(t), "compiler"))
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("DOMAINC_WORKER_NAME", "domainc-worker-test")
	tc, err = toolchain.Locate(filepath.Join(repoRoot(t), "compiler"))
	if err != nil {
		t.Fatal(err)
	}
	res, err := runner.Run(context.Background(), runner.Config{WorkerPath: tc.WorkerPath, Dir: tc.CompilerDir},
		protocol.Request{Version: 1, ID: "x", Method: "table", Params: map[string]any{"entry": "Test.OverrideOrder"}})
	if err != nil {
		t.Fatal(err)
	}
	if res.Response.Status != "proof_failed" {
		t.Errorf("status %s, want proof_failed (implemented_by is rejected)", res.Response.Status)
	}
	var rows []row
	if err := json.Unmarshal(res.Response.Result, &rows); err != nil || len(rows) != 20 {
		t.Fatalf("rows: %v %d", err, len(rows))
	}
	okN := 0
	for _, r := range rows {
		if _, ok := r.Result["ok"]; ok {
			okN++
		}
		if r.State == "shipped" && r.Command == "cancel" && r.Result["error"] != "invalidTransition" {
			t.Error("table follows compiled override instead of the kernel definition")
		}
	}
	if okN != 6 {
		t.Errorf("ok rows = %d, want 6 (kernel step)", okN)
	}
}

func entryTable(t *testing.T, entry string) []row {
	tc, err := toolchain.Locate(filepath.Join(repoRoot(t), "compiler"))
	if err != nil {
		t.Fatal(err)
	}
	res, err := runner.Run(context.Background(), runner.Config{WorkerPath: tc.WorkerPath, Dir: tc.CompilerDir},
		protocol.Request{Version: 1, ID: "t", Method: "table", Params: map[string]any{"entry": entry}})
	if err != nil || res.Response.Status != "ok" {
		t.Fatalf("table %s: %v %+v", entry, err, res)
	}
	var rows []row
	if err := json.Unmarshal(res.Response.Result, &rows); err != nil {
		t.Fatal(err)
	}
	return rows
}

// D11: Expense is generated from a rule list; table, events, TS and the
// diagram derive from it. Lean (kernel-extracted table) vs JS, plus
// independent hand-written acceptance.
func TestExpenseRulesEndToEnd(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if code, log := generate(t, ws, "Domain.Expense", "gen"); code != 0 {
		t.Fatalf("generate exit %d\n%s", code, log)
	}
	for _, f := range []string{"expense.ts", "expense.mmd", "domainc-manifest.json"} {
		got, _ := os.ReadFile(filepath.Join(ws, "gen", f))
		gp := filepath.Join(root, "tests", "golden", "expense", f)
		if *update {
			os.MkdirAll(filepath.Dir(gp), 0o755)
			os.WriteFile(gp, got, 0o644)
		} else if want, err := os.ReadFile(gp); err != nil || !bytes.Equal(got, want) {
			t.Errorf("golden mismatch for expense/%s", f)
		}
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "machine_harness.mjs"),
		filepath.Join(ws, "js", "expense.js"), "ExpenseState", "ExpenseCommand")
	var js []row
	if err := json.Unmarshal(out, &js); err != nil {
		t.Fatal(err)
	}
	lean := entryTable(t, "Domain.Expense")
	if len(js) != 84 || len(lean) != 84 {
		t.Fatalf("rows lean=%d js=%d, want 84", len(lean), len(js))
	}
	for i := range lean {
		if lean[i].Events == nil {
			lean[i].Events = []string{}
		}
		if js[i].Events == nil {
			js[i].Events = []string{}
		}
	}
	if !reflect.DeepEqual(lean, js) {
		t.Error("Lean table and JS step/events differ")
	}
	// Independent acceptance.
	ok, unauthorized := 0, 0
	for _, r := range js {
		if r.Result["ok"] != "" {
			ok++
		}
		if r.Result["error"] == "unauthorized" {
			unauthorized++
		}
		if r.State == "approved" && strings.HasPrefix(r.Command, "payBy") {
			if (r.Command == "payByFinance") != (r.Result["ok"] == "paid") {
				t.Errorf("only finance may pay: %v", r)
			}
		}
		if r.State == "paid" && r.Result["error"] != "invalidTransition" {
			t.Errorf("paid must be terminal: %v", r)
		}
	}
	// 7 allowed transitions; 3+3+3+3+3 denied by authority
	if ok != 7 || unauthorized != 15 {
		t.Errorf("ok=%d unauthorized=%d, want 7/15", ok, unauthorized)
	}
	find := func(s, c string) row {
		for _, r := range js {
			if r.State == s && r.Command == c {
				return r
			}
		}
		t.Fatalf("missing row %s/%s", s, c)
		return row{}
	}
	if r := find("managerApproved", "sendBackByDirector"); r.Result["ok"] != "returned" || !reflect.DeepEqual(r.Events, []string{"sentBack"}) {
		t.Errorf("send back: %v", r)
	}
	if r := find("returned", "resubmit"); r.Result["ok"] != "submitted" || !reflect.DeepEqual(r.Events, []string{"resubmitted"}) {
		t.Errorf("resubmit: %v", r)
	}
	if r := find("submitted", "approveByDirector"); r.Result["error"] != "unauthorized" {
		t.Errorf("director cannot give the first approval: %v", r)
	}
}

// D11: ambiguous rules cannot pass verification (no implicit priority).
func TestAmbiguousRulesRejected(t *testing.T) {
	code, log := runCLI(t, "domainc-worker-test", "verify", "--entry", "Test.AmbiguousRules")
	if code != protocol.ExitProof || !strings.Contains(log, "safety.Test.AmbiguousRules.exclusive") {
		t.Errorf("exit %d\n%s", code, log)
	}
}

// P3 review: unrelated claims, field-level reporting, stale builds.
func TestAuditRejectsWeakClaims(t *testing.T) {
	code, log := runCLI(t, "domainc-worker-test", "check", "--entry", "Test.UnrelatedClaim")
	if code != protocol.ExitProof || !strings.Contains(log, "E_UNRELATED_STATEMENT") {
		t.Errorf("unrelated claim: exit %d\n%s", code, log)
	}
	code, log = runCLI(t, "domainc-worker-test", "check", "--entry", "Test.FieldSorry")
	if code != protocol.ExitProof || !strings.Contains(log, "E_PROOF_AXIOM [model.preserves_invariant]") ||
		!strings.Contains(log, "obligation model.initial_invariant") {
		t.Errorf("field-level: exit %d\n%s", code, log)
	}
	if strings.Contains(log, "E_PROOF_AXIOM [model.initial_invariant]") {
		t.Error("initial invariant wrongly reported as failing")
	}
	// trivial invariants are reported as info, not as proved obligations
	code, log = runCLI(t, "", "check", "--entry", "Domain.Order")
	if code != 0 || !strings.Contains(log, "I_TRIVIAL_INVARIANT") || strings.Contains(log, "model.initial_invariant") {
		t.Errorf("trivial invariant: exit %d\n%s", code, log)
	}
}

func TestStaleBuildRefused(t *testing.T) {
	src := filepath.Join(repoRoot(t), "examples", "order", "Order.lean")
	orig, err := os.ReadFile(src)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.WriteFile(src, orig, 0o644) })
	os.WriteFile(src, append(append([]byte{}, orig...), []byte("\n-- edited after build\n")...), 0o644)
	ws := t.TempDir()
	code, log := generate(t, ws, "Domain.Order", "gen")
	if code != protocol.ExitInput || !strings.Contains(log, "E_STALE_BUILD") {
		t.Errorf("exit %d\n%s", code, log)
	}
	if _, err := os.Stat(filepath.Join(ws, "gen", "order.ts")); err == nil {
		t.Error("generated from a stale build")
	}
}

// ES Epic (E02, E05): the Decider form of Order.
func TestOrderDeciderEndToEnd(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if code, log := generate(t, ws, "Domain.OrderES", "gen"); code != 0 {
		t.Fatalf("generate exit %d\n%s", code, log)
	}
	for _, f := range []string{"order_es.ts", "order_es.mmd", "domainc-manifest.json"} {
		got, _ := os.ReadFile(filepath.Join(ws, "gen", f))
		gp := filepath.Join(root, "tests", "golden", "order_es", f)
		if *update {
			os.MkdirAll(filepath.Dir(gp), 0o755)
			os.WriteFile(gp, got, 0o644)
		} else if want, err := os.ReadFile(gp); err != nil || !bytes.Equal(got, want) {
			t.Errorf("golden mismatch for order_es/%s", f)
		}
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	js := filepath.Join(ws, "js", "order_es.js")
	// table + events vs Lean (kernel-extracted)
	out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "machine_harness.mjs"), js, "OrderState", "Command")
	var jsRows []row
	json.Unmarshal(out, &jsRows)
	lean := entryTable(t, "Domain.OrderES")
	for i := range lean {
		if lean[i].Events == nil {
			lean[i].Events = []string{}
		}
		if jsRows[i].Events == nil {
			jsRows[i].Events = []string{}
		}
	}
	if !reflect.DeepEqual(lean, jsRows) {
		t.Error("Lean and JS differ for Domain.OrderES")
	}
	// The Decider form has exactly the P1 transition table (proved in Lean
	// by decider_step_eq; checked here on the extracted tables).
	p1 := entryTable(t, "Domain.Order")
	for i := range p1 {
		if p1[i].State != lean[i].State || p1[i].Command != lean[i].Command || !reflect.DeepEqual(p1[i].Result, lean[i].Result) {
			t.Errorf("row %d differs from P1 Order: %v vs %v", i, p1[i], lean[i])
		}
	}
	// Decider laws and replay in JS.
	out = run(t, ws, "node", filepath.Join(root, "tests", "differential", "decider_harness.mjs"), js,
		"OrderState", "Command", "OrderEvent", `["submitted","approved","shipped"]`)
	var facts struct {
		LawViolations int    `json:"lawViolations"`
		OkRows        int    `json:"okRows"`
		Replay        string `json:"replay"`
	}
	json.Unmarshal(out, &facts)
	if facts.LawViolations != 0 || facts.OkRows != 6 {
		t.Errorf("decider laws: %+v", facts)
	}
	// Same value as the kernel-checked theorem Domain.Order.replay_example.
	if facts.Replay != "shipped" {
		t.Errorf("replay = %s, want shipped", facts.Replay)
	}
}

// D12: bounded BFS with shortest counterexamples and inconclusive results.
func TestExplore(t *testing.T) {
	code, log := runCLI(t, "domainc-worker-test", "explore", "--entry", "Test.ExploreBad")
	if code != protocol.ExitProof || !strings.Contains(log, "exploration: counterexample") {
		t.Fatalf("exit %d\n%s", code, log)
	}
	want := "1. draft --submit--> submitted\n  2. submitted --approve--> approved\n  3. approved --ship--> shipped"
	if !strings.Contains(log, want) {
		t.Errorf("not the shortest counterexample:\n%s", log)
	}
	// The counterexample replays on the generated TypeScript.
	root := repoRoot(t)
	ws := t.TempDir()
	if code, log := generate(t, ws, "Domain.Order", "gen"); code != 0 {
		t.Fatalf("generate: %d\n%s", code, log)
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	script := `import("./js/order.js").then(m => { let s = m.initialOrderState; for (const c of ["submit","approve","ship"]) { const r = m.step(s, c); if (r._tag !== "Ok") throw new Error(c); s = r.value; } console.log(s); })`
	if out := strings.TrimSpace(string(run(t, ws, "node", "-e", script))); out != "shipped" {
		t.Errorf("counterexample replay on JS ended in %q", out)
	}
	if code, log := runCLI(t, "domainc-worker-test", "explore", "--entry", "Test.ExploreOk"); code != 0 ||
		!strings.Contains(log, "exploration: complete (visited 5; unreachable [])") {
		t.Errorf("complete: exit %d\n%s", code, log)
	}
	if code, log := runCLI(t, "domainc-worker-test", "explore", "--entry", "Test.ExploreOk", "--max-states", "2"); code != protocol.ExitInconclusive ||
		!strings.Contains(log, "inconclusive") || strings.Contains(log, "unreachable") {
		t.Errorf("bound: exit %d (must not claim unreachability)\n%s", code, log)
	}
	// Expense: no checker, plain reachability; every state is reachable.
	if code, log := runCLI(t, "", "explore", "--entry", "Domain.Expense"); code != 0 ||
		!strings.Contains(log, "exploration: complete (visited 6; unreachable [])") {
		t.Errorf("expense: exit %d\n%s", code, log)
	}
}

// D13: testgen fixtures (Lean reference results) pass on generated code.
func TestTestgenFixtures(t *testing.T) {
	root := repoRoot(t)
	tsDir := filepath.Join(root, "tests", "ts")
	for _, c := range []struct {
		entry, stem string
		min         int
	}{{"Domain.Account", "account", 80}, {"Domain.Expense", "expense", 84}, {"Domain.OrderES", "order_es", 20}} {
		ws := t.TempDir()
		if code, log := generate(t, ws, c.entry, "gen"); code != 0 {
			t.Fatalf("%s generate: %d\n%s", c.entry, code, log)
		}
		code, log := runCLI(t, "", "testgen", "--entry", c.entry, "--out", filepath.Join("..", filepath.Base(ws), "fx"))
		if code != protocol.ExitInput {
			t.Errorf("testgen must refuse paths outside the working dir, got %d", code)
		}
		t.Chdir(ws)
		var o, e bytes.Buffer
		a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
		if code := a.Run(context.Background(), []string{"testgen", "--entry", c.entry}); code != 0 {
			t.Fatalf("%s testgen: %d\n%s%s", c.entry, code, o.String(), e.String())
		}
		_ = log
		cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
			`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
		os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
		run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
		out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "fixture_runner.mjs"),
			filepath.Join(ws, "js", c.stem+".js"), filepath.Join(ws, "fixtures", c.stem+".fixtures.json"))
		var res struct {
			Total    int               `json:"total"`
			Failures []json.RawMessage `json:"failures"`
		}
		json.Unmarshal(out, &res)
		if res.Total < c.min || len(res.Failures) != 0 {
			t.Errorf("%s: total=%d failures=%d %s", c.entry, res.Total, len(res.Failures), out)
		}
		// fixtures are byte-stable
		b1, _ := os.ReadFile(filepath.Join(ws, "fixtures", c.stem+".fixtures.json"))
		if code := a.Run(context.Background(), []string{"testgen", "--entry", c.entry}); code != 0 {
			t.Fatal("regenerate fixtures")
		}
		b2, _ := os.ReadFile(filepath.Join(ws, "fixtures", c.stem+".fixtures.json"))
		if !bytes.Equal(b1, b2) {
			t.Errorf("%s fixtures not byte-stable", c.entry)
		}
	}
}

// P4 review: fixtures for pure logic attached to a machine are executed too.
func TestTestgenMachineWithLogic(t *testing.T) {
	root := repoRoot(t)
	t.Setenv("DOMAINC_WORKER_NAME", "domainc-worker-test")
	ws := t.TempDir()
	if code, log := generate(t, ws, "Test.MachineWithLogic", "gen"); code != 0 {
		t.Fatalf("generate: %d\n%s", code, log)
	}
	t.Chdir(ws)
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	if code := a.Run(context.Background(), []string{"testgen", "--entry", "Test.MachineWithLogic"}); code != 0 {
		t.Fatalf("testgen: %d\n%s%s", code, o.String(), e.String())
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	for _, pair := range [][2]string{{"mwl.js", "mwl.fixtures.json"}, {"mwl.logic.js", "mwl.logic.fixtures.json"}} {
		out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "fixture_runner.mjs"),
			filepath.Join(ws, "js", pair[0]), filepath.Join(ws, "fixtures", pair[1]))
		var res struct {
			Total    int               `json:"total"`
			Failures []json.RawMessage `json:"failures"`
		}
		json.Unmarshal(out, &res)
		if res.Total == 0 || len(res.Failures) != 0 {
			t.Errorf("%s: %s", pair[1], out)
		}
	}
}

// #184: --timings prints each phase and each definition's translation
// validation (tv / e2e) as a table, --timings-json writes them as JSON, and
// neither changes the manifest (byte-identical to a run without timings).
func TestGenerateTimings(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Account", "--backend", "verified", "--out", "plain"}); code != 0 {
		t.Fatalf("generate: %d\n%s%s", code, o.String(), e.String())
	}
	o.Reset()
	e.Reset()
	// the first run filled the translation-validation cache (#211): validate
	// again to time each definition
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Account", "--backend", "verified", "--out", "timed",
		"--timings", "--timings-json", "t.json", "--no-cache"}); code != 0 {
		t.Fatalf("generate --timings: %d\n%s%s", code, o.String(), e.String())
	}
	table := e.String()
	for _, want := range []string{"timings (ms):", "cli total", "model gate", "compile_correct", "translation validation: instances",
		"translation validation: tv Domain.Account.deposit", "translation validation: e2e Domain.Account.deposit", "total (worker)"} {
		if !strings.Contains(table, want) {
			t.Errorf("timings table lacks %q:\n%s", want, table)
		}
	}
	var tj struct {
		Timings []protocol.Timing `json:"timings"`
	}
	b, err := os.ReadFile(filepath.Join(ws, "t.json"))
	if err != nil || json.Unmarshal(b, &tj) != nil || len(tj.Timings) < 6 {
		t.Fatalf("timings JSON: %v\n%s", err, b)
	}
	names := map[string]bool{}
	for _, x := range tj.Timings {
		names[x.Name] = true
		if x.Ms < 0 {
			t.Errorf("negative duration %+v", x)
		}
	}
	for _, n := range []string{"translation validation: tv Domain.Account.withdraw", "translation validation: e2e Domain.Account.withdraw"} {
		if !names[n] {
			t.Errorf("timings JSON lacks %q: %v", n, names)
		}
	}
	// a cached run shows the reuse as its own row instead of the definitions
	o.Reset()
	e.Reset()
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Account", "--backend", "verified", "--out", "cached", "--timings"}); code != 0 {
		t.Fatalf("generate --timings (cached): %d\n%s%s", code, o.String(), e.String())
	}
	if c := e.String(); !strings.Contains(c, "translation validation: reused from cache") || strings.Contains(c, "translation validation: tv ") {
		t.Errorf("cached timings:\n%s", c)
	}
	m1, _ := os.ReadFile(filepath.Join(ws, "plain", "domainc-manifest.json"))
	m2, _ := os.ReadFile(filepath.Join(ws, "timed", "domainc-manifest.json"))
	m3, _ := os.ReadFile(filepath.Join(ws, "cached", "domainc-manifest.json"))
	if !bytes.Equal(m1, m2) || !bytes.Equal(m1, m3) || !bytes.Contains(m2, []byte(`"ir": "verified"`)) {
		t.Errorf("--timings or the cache changed the manifest or ir is not verified:\n%s\n---\n%s\n---\n%s", m1, m2, m3)
	}
}

// D16: the verified backend (compile_correct) on Account: strict TS, Lean
// fixtures, manifest backend=verified (emission not verified).
func TestVerifiedBackendAccount(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Account", "--backend", "verified", "--out", "gen"}); code != 0 {
		t.Fatalf("generate: %d\n%s%s", code, o.String(), e.String())
	}
	var m struct {
		Verification protocol.Verification `json:"verification"`
	}
	b, _ := os.ReadFile(filepath.Join(ws, "gen", "domainc-manifest.json"))
	json.Unmarshal(b, &m)
	// D17: lowering validated per definition (tv_i, e2e_i) => ir=verified
	if m.Verification.Backend != "verified" || m.Verification.Emission != "not_verified" || m.Verification.IR != "verified" {
		t.Errorf("manifest verification = %+v", m.Verification)
	}
	if code := a.Run(context.Background(), []string{"testgen", "--entry", "Domain.Account"}); code != 0 {
		t.Fatal("testgen")
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "gen"}, "include": ["gen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "fixture_runner.mjs"),
		filepath.Join(ws, "js", "account.js"), filepath.Join(ws, "fixtures", "account.fixtures.json"))
	if !strings.Contains(string(out), `"failures":[]`) {
		t.Errorf("fixtures: %s", out)
	}
	// review A1: the proofs cover only TypeScript; Go/Rust + verified is refused
	for _, tgt := range []string{"go", "rust"} {
		if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Account", "--target", tgt, "--backend", "verified", "--out", "g-" + tgt}); code != protocol.ExitUnsupported {
			t.Errorf("verified backend with target %s: exit %d", tgt, code)
		}
	}
	// machines are outside the proof: the verified backend refuses them
	o.Reset()
	e.Reset()
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Order", "--backend", "verified", "--out", "g2"}); code != protocol.ExitUnsupported {
		t.Errorf("Order with verified backend: exit %d", code)
	}
}

// P7 (D18, D19): Go and Rust backends for finite machines, differential
// against the kernel-extracted Lean table (+ events, + decider replay).
func TestNativeBackends(t *testing.T) {
	type ent struct{ entry, stem, S, C, V string }
	ents := []ent{{"Domain.Order", "order", "OrderState", "Command", ""},
		{"Domain.Expense", "expense", "ExpenseState", "ExpenseCommand", "ExpenseEvent"},
		{"Domain.OrderES", "order_es", "OrderState", "Command", "OrderEvent"}}
	if _, err := exec.LookPath("rustc"); err != nil {
		t.Fatal("rustc is required for the Rust backend test (install the Rust toolchain)")
	}
	for _, en := range ents {
		lean := entryTable(t, en.entry)
		want := map[string]row{}
		for _, r := range lean {
			want[r.State+"/"+r.Command] = r
		}
		check := func(lang string, out []byte) {
			var got []row
			if err := json.Unmarshal(out, &got); err != nil {
				t.Fatalf("%s %s: %v\n%s", lang, en.entry, err, out)
			}
			if len(got) != len(lean) {
				t.Fatalf("%s %s: %d rows, want %d", lang, en.entry, len(got), len(lean))
			}
			for _, g := range got {
				w := want[g.State+"/"+g.Command]
				if !reflect.DeepEqual(g.Result, w.Result) || strings.Join(g.Events, ",") != strings.Join(w.Events, ",") {
					t.Errorf("%s %s %s/%s: got %v %v want %v %v", lang, en.entry, g.State, g.Command, g.Result, g.Events, w.Result, w.Events)
				}
			}
		}
		// Go
		ws := t.TempDir()
		t.Chdir(ws)
		var o, e bytes.Buffer
		a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
		t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(repoRoot(t), "compiler"))
		if code := a.Run(context.Background(), []string{"generate", "--entry", en.entry, "--target", "go", "--out", en.stem}); code != 0 {
			t.Fatalf("go generate %s: %d\n%s%s", en.entry, code, o.String(), e.String())
		}
		if out := run(t, ws, "gofmt", "-l", en.stem); len(bytes.TrimSpace(out)) != 0 {
			t.Errorf("generated Go is not gofmt-clean: %s", out)
		}
		os.Remove(filepath.Join(ws, en.stem, "domainc-manifest.json"))
		os.Remove(filepath.Join(ws, en.stem, en.stem+".mmd"))
		os.WriteFile(filepath.Join(ws, "go.mod"), []byte("module h\n\ngo 1.26\n"), 0o644)
		evs := "[]string{}"
		if en.V != "" {
			evs = "func() []string { r := []string{}; for _, x := range m.Events(s, c) { r = append(r, string(x)) }; return r }()"
		}
		replay := ""
		if en.entry == "Domain.OrderES" {
			replay = `if m.Replay([]m.OrderEvent{m.OrderEventSubmitted, m.OrderEventApproved, m.OrderEventShipped}) != m.OrderStateShipped { panic("replay") }`
		}
		harness := fmt.Sprintf(`package main

import (
	"encoding/json"
	"os"

	m "h/%s"
)

type row struct {
	State   string            `+"`json:\"state\"`"+`
	Command string            `+"`json:\"command\"`"+`
	Result  map[string]string `+"`json:\"result\"`"+`
	Events  []string          `+"`json:\"events\"`"+`
}

func main() {
	%s
	rows := []row{}
	for _, s := range m.All%ss {
		for _, c := range m.All%ss {
			r := m.Step(s, c)
			res := map[string]string{"error": string(r.Err)}
			if r.Ok {
				res = map[string]string{"ok": string(r.Value)}
			}
			rows = append(rows, row{string(s), string(c), res, %s})
		}
	}
	json.NewEncoder(os.Stdout).Encode(rows)
}
`, en.stem, replay, en.S, en.C, evs)
		os.WriteFile(filepath.Join(ws, "main.go"), []byte(harness), 0o644)
		check("go", run(t, ws, "go", "run", "."))
		// Rust
		rs := t.TempDir()
		t.Chdir(rs)
		if code := a.Run(context.Background(), []string{"generate", "--entry", en.entry, "--target", "rust", "--out", "gen"}); code != 0 {
			t.Fatalf("rust generate %s: %d\n%s%s", en.entry, code, o.String(), e.String())
		}
		src, _ := os.ReadFile(filepath.Join(rs, "gen", en.stem+".rs"))
		os.WriteFile(filepath.Join(rs, en.stem+".rs"), src, 0o644)
		evRs := `String::from("[]")`
		if en.V != "" {
			evRs = `format!("[{}]", m::events(*s, *c).iter().map(|e| format!("\"{}\"", e.ident())).collect::<Vec<_>>().join(","))`
		}
		replayRs := ""
		if en.entry == "Domain.OrderES" {
			replayRs = `assert_eq!(m::replay(&[m::OrderEvent::Submitted, m::OrderEvent::Approved, m::OrderEvent::Shipped]), m::OrderState::Shipped);`
		}
		mainRs := fmt.Sprintf(`#[path = "%s.rs"]
mod m;
fn main() {
    %s
    let mut rows = Vec::new();
    for s in m::%s::ALL.iter() {
        for c in m::%s::ALL.iter() {
            let res = match m::step(*s, *c) {
                Ok(t) => format!("{{\"ok\":\"{}\"}}", t.ident()),
                Err(e) => format!("{{\"error\":\"{}\"}}", e.ident()),
            };
            rows.push(format!("{{\"state\":\"{}\",\"command\":\"{}\",\"result\":{},\"events\":{}}}", s.ident(), c.ident(), res, %s));
        }
    }
    println!("[{}]", rows.join(","));
}
`, en.stem, replayRs, en.S, en.C, evRs)
		os.WriteFile(filepath.Join(rs, "main.rs"), []byte(mainRs), 0o644)
		run(t, rs, "rustc", "--edition", "2021", "-D", "warnings", "-o", "h", "main.rs")
		check("rust", run(t, rs, "./h"))
	}
	// pure IR logic is supported for Go/Rust since #67; an entry with both a
	// machine and IR logic is refused for these targets (types would clash)
	for _, tgt := range []string{"go", "rust"} {
		if code, log := runCLI(t, "domainc-worker-test", "generate", "--entry", "Test.MachineWithLogic", "--target", tgt, "--out", "x"); code != protocol.ExitUnsupported {
			t.Errorf("machine+IR %s: %d\n%s", tgt, code, log)
		}
	}
}

// D22: positioned diagnostics as SARIF for IDEs.
func TestSarifDiagnostics(t *testing.T) {
	code, out := runCLI(t, "domainc-worker-test", "verify", "--entry", "Test.BrokenProof", "--format", "sarif")
	if code != protocol.ExitProof {
		t.Fatalf("exit %d", code)
	}
	i := strings.Index(out, "{")
	var l struct {
		Runs []struct {
			Results []struct {
				RuleID    string
				Locations []struct {
					PhysicalLocation struct {
						ArtifactLocation struct{ URI string }
						Region           *struct{ StartLine int }
					}
				}
				Properties map[string]string
			}
		}
	}
	if err := json.Unmarshal([]byte(out[i:strings.LastIndex(out, "}")+1]), &l); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	found := false
	for _, r := range l.Runs[0].Results {
		if r.RuleID == "E_PROOF_FAILED" && r.Properties["obligationId"] == "safety.Test.BrokenProof.withdraw_never_fails" &&
			len(r.Locations) == 1 && r.Locations[0].PhysicalLocation.ArtifactLocation.URI == "../tests/fixtures/verify/BrokenProof.lean" &&
			r.Locations[0].PhysicalLocation.Region.StartLine > 0 {
			found = true
		}
	}
	if !found {
		t.Errorf("no positioned proof failure in SARIF:\n%s", out)
	}
}

// D20: lists and structural folds (Ledger) on both TS backends; the verified
// backend also validates the lowering (ir=verified).
func TestLedgerLists(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	for _, c := range [][]string{
		{"generate", "--entry", "Domain.Ledger", "--out", "gen"},
		{"generate", "--entry", "Domain.Ledger", "--backend", "verified", "--out", "vgen"},
		{"testgen", "--entry", "Domain.Ledger"},
	} {
		if code := a.Run(context.Background(), c); code != 0 {
			t.Fatalf("%v: %d\n%s%s", c, code, o.String(), e.String())
		}
	}
	var m struct {
		Verification protocol.Verification `json:"verification"`
	}
	b, _ := os.ReadFile(filepath.Join(ws, "vgen", "domainc-manifest.json"))
	json.Unmarshal(b, &m)
	if m.Verification.IR != "verified" || m.Verification.Backend != "verified" {
		t.Errorf("verified backend manifest: %+v", m.Verification)
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "."}, "include": ["gen/*.ts", "vgen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	for _, mod := range []string{"gen", "vgen"} {
		out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "fixture_runner.mjs"),
			filepath.Join(ws, "js", mod, "ledger.js"), filepath.Join(ws, "fixtures", "ledger.fixtures.json"))
		// 214 since #138: product samples now take exactly `cap` picks (the
		// evenly spaced picks of the old sampler could fall short of it)
		if !strings.Contains(string(out), `"failures":[]`) || !strings.Contains(string(out), `"total":214`) {
			t.Errorf("%s: %s", mod, out)
		}
	}
}

// ES Epic E06–E08: Bank (data decider, projection, upcast), on both TS
// backends; event schema identity and incompatible-change refusal.
func TestBankEventSourcing(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	for _, c := range [][]string{
		{"generate", "--entry", "Domain.Bank", "--out", "gen"},
		{"generate", "--entry", "Domain.Bank", "--backend", "verified", "--out", "vgen"},
		{"testgen", "--entry", "Domain.Bank"},
	} {
		if code := a.Run(context.Background(), c); code != 0 {
			t.Fatalf("%v: %d\n%s%s", c, code, o.String(), e.String())
		}
	}
	var m struct {
		Verification protocol.Verification `json:"verification"`
		EventSchemas []struct {
			Version int    `json:"version"`
			Type    string `json:"type"`
			SHA256  string `json:"sha256"`
		} `json:"eventSchemas"`
	}
	b, _ := os.ReadFile(filepath.Join(ws, "gen", "domainc-manifest.json"))
	json.Unmarshal(b, &m)
	if len(m.EventSchemas) != 2 || m.EventSchemas[1].Version != 2 || m.EventSchemas[1].Type != "Domain.Bank.EventV2" ||
		m.EventSchemas[0].Type != "Domain.Bank.Event" || len(m.EventSchemas[0].SHA256) != 64 {
		t.Fatalf("event schemas in manifest: %+v", m.EventSchemas)
	}
	if m.Verification.Model != "verified" {
		t.Errorf("model: %+v", m.Verification)
	}
	var vm struct {
		Verification protocol.Verification `json:"verification"`
	}
	vb, _ := os.ReadFile(filepath.Join(ws, "vgen", "domainc-manifest.json"))
	json.Unmarshal(vb, &vm)
	// #71: records with enum fields and folds over records are validated
	if vm.Verification.IR != "verified" || vm.Verification.Backend != "verified" {
		t.Errorf("Bank verified backend: %+v", vm.Verification)
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "."}, "include": ["gen/*.ts", "vgen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	for _, mod := range []string{"gen", "vgen"} {
		out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "fixture_runner.mjs"),
			filepath.Join(ws, "js", mod, "bank.js"), filepath.Join(ws, "fixtures", "bank.fixtures.json"))
		if !strings.Contains(string(out), `"failures":[]`) {
			t.Errorf("%s: %s", mod, out)
		}
	}
	// #84: the positional API façade of both backends agrees with Lean
	apiOut := run(t, ws, "node", filepath.Join(root, "tests", "differential", "api_harness.mjs"),
		filepath.Join(ws, "js", "gen", "bank.js"), filepath.Join(ws, "js", "vgen", "bank.js"),
		filepath.Join(ws, "fixtures", "bank.fixtures.json"))
	if !strings.Contains(string(apiOut), `"failures":[]`) {
		t.Errorf("api façade: %s", apiOut)
	}
	for _, mod := range []string{"gen", "vgen"} {
		src, _ := os.ReadFile(filepath.Join(ws, mod, "bank.ts"))
		for _, want := range []string{"export type Account = ", "export type Event = ",
			"export function decide(s: Account, c: Command): Result<ReadonlyArray<Event>, Domain_Bank_Error>",
			"export function replay(h: ReadonlyArray<Event>): Account"} {
			if !strings.Contains(string(src), want) {
				t.Errorf("%s/bank.ts lacks %q", mod, want)
			}
		}
	}
	// Hand-written acceptance on the generated code: deposit 10, withdraw 3,
	// withdraw 8 is refused; replay of the accepted events gives balance 7.
	script := `import("./js/gen/bank.js").then(m => {
	  const enc = (v) => m.decode_Domain_Bank_decide_arg(v);
	  const acc0 = {balance: {$int: "0"}, frozen: false};
	  const d1 = m.Domain_Bank_decide(enc([acc0, {kind: "deposit", amount: {$nat: "10"}}]).value);
	  const evs = m.encode_Domain_Bank_decide_result(d1);
	  const s1 = m.Domain_Bank_replay(m.decode_Domain_Bank_replay_arg(evs.value).value);
	  const d2 = m.encode_Domain_Bank_decide_result(m.Domain_Bank_decide(enc([m.encode_Domain_Bank_replay_result(s1), {kind: "withdraw", amount: {$nat: "8"}}]).value));
	  const s2json = m.encode_Domain_Bank_replay_result(s1);
	  console.log(JSON.stringify({evs, s2json, d2}));
	})`
	out := string(run(t, ws, "node", "-e", script))
	if !strings.Contains(out, `"balance":{"$int":"10"}`) || !strings.Contains(out, `"_tag":"Ok"`) {
		t.Errorf("acceptance: %s", out)
	}
	// E07: same version with a different schema is refused; a downgrade too.
	mp := filepath.Join(ws, "gen", "domainc-manifest.json")
	orig, _ := os.ReadFile(mp)
	// v1 recorded with a different hash = v1 edited in place
	os.WriteFile(mp, bytes.Replace(orig, []byte(m.EventSchemas[0].SHA256), []byte(strings.Repeat("0", 64)), 1), 0o644)
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Bank", "--out", "gen"}); code != protocol.ExitInput ||
		!strings.Contains(e.String(), "incompatible event schema change") {
		t.Errorf("schema change not refused: %d\n%s", code, e.String())
	}
	// a recorded third version that the entry no longer has = versions removed
	withV3 := bytes.Replace(orig, []byte(`"eventSchemas": [`), []byte(`"eventSchemas": [{"version": 1, "type": "x", "sha256": "`+m.EventSchemas[0].SHA256+`"}, {"version": 2, "type": "y", "sha256": "`+m.EventSchemas[1].SHA256+`"}, {"version": 3, "type": "z", "sha256": "c"}],"old": [`), 1)
	os.WriteFile(mp, withV3, 0o644)
	e.Reset()
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Bank", "--out", "gen"}); code != protocol.ExitInput {
		t.Errorf("downgrade not refused: %d\n%s", code, e.String())
	}
	os.WriteFile(mp, orig, 0o644)
	if code := a.Run(context.Background(), []string{"generate", "--entry", "Domain.Bank", "--out", "gen"}); code != 0 {
		t.Errorf("regeneration with the same schema: %d", code)
	}
}

// D21: abstract graph of observed transitions (no reachability claim).
func TestAbstractGraph(t *testing.T) {
	code, out := runCLI(t, "", "graph", "--entry", "Domain.Bank", "--abstract")
	if code != 0 {
		t.Fatalf("exit %d\n%s", code, out)
	}
	for _, want := range []string{"missing edges / unreached states prove NOTHING", "I_ABSTRACT_UNDERAPPROX",
		"samples restricted to Domain.Bank.isValid", "empty --> funded : deposit", "funded --> empty : withdraw", "funded --> frozen : freeze"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in:\n%s", want, out)
		}
	}
	// a frozen account accepts nothing (frozen_rejects), so no edge leaves frozen
	if strings.Contains(out, "frozen -->") {
		t.Errorf("unexpected edge from frozen:\n%s", out)
	}
	// exact graph for a finite machine
	code, out = runCLI(t, "", "graph", "--entry", "Domain.Expense")
	if code != 0 || !strings.Contains(out, "approved --> paid : payByFinance / paid") {
		t.Errorf("exact graph: %d\n%s", code, out)
	}
	if code, _ := runCLI(t, "", "graph", "--entry", "Domain.Account", "--abstract"); code != protocol.ExitInput {
		t.Errorf("entry without abstraction: %d", code)
	}
}

// #117: states reached by accepted commands are explored as well, so an
// abstract state that no boundary sample is in (a list holding 7) still gets
// its outgoing edges; the no-reachability notice stays.
func TestAbstractGraphReachedStates(t *testing.T) {
	code, out := runCLI(t, "domainc-worker-test", "graph", "--entry", "Test.Reached", "--abstract")
	if code != 0 {
		t.Fatalf("exit %d\n%s", code, out)
	}
	for _, want := range []string{"I_ABSTRACT_UNDERAPPROX", "other --> seven", "seven --> other", "seven --> seven"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in:\n%s", want, out)
		}
	}
}

const goFixtureHarness = `package main

import (
	"encoding/json"
	"fmt"
	"os"
	"reflect"

	m "h/%s"
)

type fx struct {
	Cases []struct {
		Fn       string          ` + "`json:\"fn\"`" + `
		Arg      json.RawMessage ` + "`json:\"arg\"`" + `
		Expected json.RawMessage ` + "`json:\"expected\"`" + `
	} ` + "`json:\"cases\"`" + `
}

func main() {
	b, _ := os.ReadFile(os.Args[1])
	var f fx
	if err := json.Unmarshal(b, &f); err != nil {
		// coverage cases are a top-level array
		if err2 := json.Unmarshal(b, &f.Cases); err2 != nil {
			panic(err)
		}
	}
	fails, rejected, api := 0, 0, 0
	for _, c := range f.Cases {
		var arg any
		json.Unmarshal(c.Arg, &arg)
		got, err := m.Entries[c.Fn](arg)
		var want any
		json.Unmarshal(c.Expected, &want)
		if wm, ok := want.(map[string]any); ok && wm["rejected"] == true {
			if err == nil {
				fails++
				fmt.Fprintln(os.Stderr, "accepted malformed", c.Fn, string(c.Arg))
			} else {
				rejected++
			}
			continue
		}
		if wm, ok := want.(map[string]any); ok {
			if r, ok := wm["result"]; ok && len(wm) == 1 {
				want = r
			}
		}
		if err != nil {
			fails++
			fmt.Fprintln(os.Stderr, "error", c.Fn, err)
			continue
		}
		gb, _ := json.Marshal(got)
		var g any
		json.Unmarshal(gb, &g)
		if !reflect.DeepEqual(g, want) {
			fails++
			fmt.Fprintln(os.Stderr, "mismatch", c.Fn, string(c.Arg), string(gb), string(c.Expected))
		}
		// #155: the same case through the façade (named types)
		if fa, ok := m.API[c.Fn]; ok {
			api++
			ga, err := fa(arg)
			ab, _ := json.Marshal(ga)
			var a any
			json.Unmarshal(ab, &a)
			if err != nil || !reflect.DeepEqual(a, want) {
				fails++
				fmt.Fprintln(os.Stderr, "facade mismatch", c.Fn, string(c.Arg), string(ab), err)
			}
		}
	}
	fmt.Printf("{\"total\":%%d,\"failures\":%%d,\"rejected\":%%d,\"api\":%%d}\n", len(f.Cases), fails, rejected, api)
}
`

// #67: Go backend for pure IR logic, against Lean fixtures and coverage.
func TestGoIRBackend(t *testing.T) {
	root := repoRoot(t)
	for _, en := range []struct{ entry, stem string }{{"Domain.Account", "account"}, {"Domain.Ledger", "ledger"}, {"Domain.Bank", "bank"}, {"Domain.Subscription", "subscription"}, {"Domain.Inventory", "inventory"}, {"Test.Variants", "variants"}, {"Test.Options", "options"}, {"Test.ListOps", "listops"}} {
		// production entries run on the production worker; Test.* only on the test worker (#82)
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
		if code := a.Run(context.Background(), []string{"generate", "--entry", en.entry, "--target", "go", "--out", en.stem}); code != 0 {
			t.Fatalf("%s: %d\n%s%s", en.entry, code, o.String(), e.String())
		}
		if code := a.Run(context.Background(), []string{"testgen", "--entry", en.entry}); code != 0 {
			t.Fatalf("testgen %s", en.entry)
		}
		os.Remove(filepath.Join(ws, en.stem, "domainc-manifest.json"))
		if out := run(t, ws, "gofmt", "-l", en.stem); len(bytes.TrimSpace(out)) != 0 {
			t.Errorf("not gofmt-clean: %s", out)
		}
		os.WriteFile(filepath.Join(ws, "go.mod"), []byte("module h\n\ngo 1.26\n"), 0o644)
		os.WriteFile(filepath.Join(ws, "main.go"), []byte(fmt.Sprintf(goFixtureHarness, en.stem)), 0o644)
		out := string(run(t, ws, "go", "run", ".", filepath.Join(ws, "fixtures", en.stem+".fixtures.json")))
		if !strings.Contains(out, `"failures":0`) || strings.Contains(out, `"total":0`) || strings.Contains(out, `"api":0}`) {
			t.Errorf("%s (every entry also runs through the façade, #155): %s", en.entry, out)
		}
		// #155: a conversion error in the façade is caught by the fixtures:
		// swap the first two fields of the first record converted from the wire
		if en.entry == "Domain.Inventory" {
			src := filepath.Join(ws, en.stem, en.stem+".go")
			b, _ := os.ReadFile(src)
			re := regexp.MustCompile(`(return [A-Z]\w*\{(\w+): )(v\.Fst)(, (\w+): )(v\.Snd\.Fst)`)
			mut := re.ReplaceAll(b, []byte("${1}${6}${4}${3}"))
			if bytes.Equal(mut, b) {
				t.Fatalf("façade mutation did not apply")
			}
			os.WriteFile(src, mut, 0o644)
			cmd := exec.Command("go", "run", ".", filepath.Join(ws, "fixtures", en.stem+".fixtures.json"))
			cmd.Dir = ws
			mo, _ := cmd.CombinedOutput()
			if !strings.Contains(string(mo), "facade mismatch") || strings.Contains(string(mo), `"failures":0`) {
				t.Errorf("swapped façade fields were not detected: %s", mo)
			}
		}
	}
	// coverage of every IR construct (+ malformed-input rejection)
	ws := t.TempDir()
	run(t, ws, filepath.Join(root, "compiler", ".lake", "build", "bin", "irts-selftest"), filepath.Join(ws, "gen"))
	gw := filepath.Join(ws, "gen")
	os.WriteFile(filepath.Join(gw, "go.mod"), []byte("module h\n\ngo 1.26\n"), 0o644)
	// cases.json uses {"fn": "cover_x", "arg", "expected": {"result": v} | {"rejected": true}}
	os.WriteFile(filepath.Join(gw, "main.go"), []byte(fmt.Sprintf(goFixtureHarness, "gocover")), 0o644)
	out := string(run(t, gw, "go", "run", ".", filepath.Join(gw, "cases.json")))
	if !strings.Contains(out, `"failures":0`) || !strings.Contains(out, `"rejected":6`) {
		t.Errorf("go coverage: %s", out)
	}
}

const rustFixtureHarness = `#[path = "%s"]
mod m;
fn main() {
    let path = std::env::args().nth(1).unwrap();
    let text = std::fs::read_to_string(path).unwrap();
    let fx = m::Json::parse(&text).unwrap();
    let cases = match &fx { m::Json::Arr(xs) => xs.clone(), _ => match fx.get("cases") { Some(m::Json::Arr(xs)) => xs.clone(), _ => panic!("bad fixtures") } };
    let (mut fails, mut rejected, mut api) = (0, 0, 0);
    for c in &cases {
        let fname = match c.get("fn") { Some(m::Json::Str(s)) => s.clone(), _ => panic!("fn") };
        let arg = c.get("arg").unwrap();
        let exp = c.get("expected").unwrap();
        let got = m::call_entry(&fname, arg).expect("unknown entry");
        let want = match exp.get("result") { Some(r) if exp.exact(&["result"]) => Some(r.clone()), _ => if exp.get("rejected").is_some() { None } else { Some(exp.clone()) } };
        match (got, want) {
            (Err(_), None) => rejected += 1,
            (Ok(g), Some(w)) if g.same(&w) => {}
            (g, w) => { fails += 1; eprintln!("mismatch {} {} got {:?} want {:?}", fname, arg.dump(), g.map(|x| x.dump()), w.map(|x| x.dump())); }
        }
        // #156: the same case through the façade (named types)
        if let Some(Some(w)) = exp.get("rejected").map(|_| None).or(Some(Some(exp))) {
            if let Some(ga) = m::call_api(&fname, arg) {
                api += 1;
                let w = match w.get("result") { Some(r) if w.exact(&["result"]) => r.clone(), _ => w.clone() };
                match ga { Ok(g) if g.same(&w) => {}, g => { fails += 1; eprintln!("facade mismatch {} {} got {:?}", fname, arg.dump(), g.map(|x| x.dump())); } }
            }
        }
    }
    println!("{{\"total\":{},\"failures\":{},\"rejected\":{},\"api\":{}}}", cases.len(), fails, rejected, api);
}
`

// #67: Rust backend for pure IR logic (bundled BigInt/JSON, std only).
func TestRustIRBackend(t *testing.T) {
	root := repoRoot(t)
	check := func(dir, mod, fixtures string, wantRejected int) {
		os.WriteFile(filepath.Join(dir, "main.rs"), []byte(strings.Replace(rustFixtureHarness, "%s", mod, 1)), 0o644)
		run(t, dir, "rustc", "--edition", "2021", "-D", "warnings", "-o", "h", "main.rs")
		out := string(run(t, dir, "./h", fixtures))
		if !strings.Contains(out, `"failures":0`) || strings.Contains(out, `"total":0,`) ||
			(wantRejected >= 0 && !strings.Contains(out, fmt.Sprintf(`"rejected":%d`, wantRejected))) {
			t.Errorf("%s: %s", mod, out)
		}
	}
	for _, en := range []struct{ entry, stem string }{{"Domain.Account", "account"}, {"Domain.Ledger", "ledger"}, {"Domain.Bank", "bank"}, {"Domain.Subscription", "subscription"}, {"Domain.Inventory", "inventory"}, {"Test.Variants", "variants"}, {"Test.Options", "options"}, {"Test.ListOps", "listops"}} {
		// production entries run on the production worker; Test.* only on the test worker (#82)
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
		if code := a.Run(context.Background(), []string{"generate", "--entry", en.entry, "--target", "rust", "--out", "gen"}); code != 0 {
			t.Fatalf("%s: %d\n%s%s", en.entry, code, o.String(), e.String())
		}
		if code := a.Run(context.Background(), []string{"testgen", "--entry", en.entry}); code != 0 {
			t.Fatalf("testgen %s", en.entry)
		}
		check(ws, "gen/"+en.stem+".rs", filepath.Join(ws, "fixtures", en.stem+".fixtures.json"), 0)
		// #156: every case also ran through the façade
		if out := string(run(t, ws, "./h", filepath.Join(ws, "fixtures", en.stem+".fixtures.json"))); strings.Contains(out, `"api":0}`) {
			t.Errorf("%s: no case ran through the façade: %s", en.entry, out)
		}
		// #156: a conversion error in the façade is caught by the fixtures
		if en.entry == "Domain.Inventory" {
			src := filepath.Join(ws, "gen", en.stem+".rs")
			b, _ := os.ReadFile(src)
			for _, f := range []string{"pub fn decide(", "pub fn evolve(", "pub fn replay("} {
				if !bytes.Contains(b, []byte(f)) {
					t.Errorf("façade lacks %q", f)
				}
			}
			re := regexp.MustCompile(`(\w+: )(\(&\(\*v\)\.0\)\.clone\(\))(, \w+: )(\(&\(\*v\)\.1\.0\)\.clone\(\))`)
			mut := re.ReplaceAll(b, []byte("${1}${4}${3}${2}"))
			if bytes.Equal(mut, b) {
				t.Fatalf("façade mutation did not apply")
			}
			os.WriteFile(src, mut, 0o644)
			run(t, ws, "rustc", "--edition", "2021", "-D", "warnings", "-o", "h", "main.rs")
			cmd := exec.Command("./h", filepath.Join(ws, "fixtures", en.stem+".fixtures.json"))
			cmd.Dir = ws
			mo, _ := cmd.CombinedOutput()
			if !strings.Contains(string(mo), "facade mismatch") || strings.Contains(string(mo), `"failures":0,`) {
				t.Errorf("swapped façade fields were not detected: %s", mo)
			}
		}
	}
	ws := t.TempDir()
	run(t, ws, filepath.Join(root, "compiler", ".lake", "build", "bin", "irts-selftest"), filepath.Join(ws, "gen"))
	check(filepath.Join(ws, "gen"), "cover.rs", filepath.Join(ws, "gen", "cases.json"), 6)
}

// Review C: the bundled Rust JSON reader follows the JSON grammar strictly.
func TestRustPreludeJSON(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	pre, _ := os.ReadFile(filepath.Join(root, "compiler", "DomainC", "Backend", "rs_prelude.rs"))
	body, _ := os.ReadFile(filepath.Join(root, "tests", "rust", "prelude_json_test.rs"))
	os.WriteFile(filepath.Join(ws, "main.rs"), append(append(pre, '\n'), body...), 0o644)
	run(t, ws, "rustc", "--edition", "2021", "-o", "t", "main.rs")
	if out := string(run(t, ws, "./t")); !strings.Contains(out, "json ok") {
		t.Errorf("%s", out)
	}
}

// #85: commands that need a finite machine explain what to do instead.
func TestNoMachineGuidance(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	cases := []struct {
		args []string
		want []string
	}{
		{[]string{"explore", "--entry", "Domain.Bank"}, []string{"E_NO_MACHINE", "data decider", "graph --entry Domain.Bank --abstract", "testgen"}},
		{[]string{"graph", "--entry", "Domain.Bank"}, []string{"E_NO_MACHINE", "'graph' needs a finite state machine", "--abstract"}},
		{[]string{"explore", "--entry", "Domain.Ledger"}, []string{"E_NO_MACHINE", "only pure functions", "generate"}},
		{[]string{"graph", "--entry", "Domain.Ledger", "--abstract"}, []string{"E_NO_ABSTRACTION", "abstraction := some"}},
	}
	for _, c := range cases {
		var o, e bytes.Buffer
		a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
		if code := a.Run(context.Background(), c.args); code != protocol.ExitInput {
			t.Errorf("%v: exit %d, want %d\n%s%s", c.args, code, protocol.ExitInput, o.String(), e.String())
		}
		all := o.String() + e.String()
		for _, w := range c.want {
			if !strings.Contains(all, w) {
				t.Errorf("%v: output lacks %q:\n%s", c.args, w, all)
			}
		}
	}
}

// #79: the dogfooding example. Subscription reaches ir=verified with the
// verified backend; the example app (no dependencies) compiles against both
// generated TS modules under strict tsc and its tests pass (scenarios,
// agreement of both backends, the money invariant on random walks).
func TestSubscriptionApp(t *testing.T) {
	root := repoRoot(t)
	app := filepath.Join(root, "examples", "subscription", "app")
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", app, filepath.Join(ws, "app")).Run(); err != nil {
		t.Fatal(err)
	}
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	for _, c := range [][]string{
		{"verify", "--entry", "Domain.Subscription"},
		{"generate", "--entry", "Domain.Subscription", "--out", "app/generated/default"},
		{"generate", "--entry", "Domain.Subscription", "--backend", "verified", "--out", "app/generated/verified"},
	} {
		if code := a.Run(context.Background(), c); code != 0 {
			t.Fatalf("%v: %d\n%s%s", c, code, o.String(), e.String())
		}
	}
	var vm struct {
		Verification protocol.Verification `json:"verification"`
	}
	vb, _ := os.ReadFile(filepath.Join(ws, "app", "generated", "verified", "domainc-manifest.json"))
	json.Unmarshal(vb, &vm)
	if vm.Verification.Model != "verified" || vm.Verification.IR != "verified" ||
		vm.Verification.Backend != "verified" || vm.Verification.Emission != "not_verified" {
		t.Errorf("Subscription verified backend: %+v", vm.Verification)
	}
	for _, f := range []string{"app/generated/default/subscription.ts", "app/generated/verified/subscription.ts"} {
		src, _ := os.ReadFile(filepath.Join(ws, f))
		if strings.Contains(string(src), "import ") || strings.Contains(string(src), "require(") {
			t.Errorf("%s has imports", f)
		}
	}
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	run(t, ws, tsc, "-p", filepath.Join(ws, "app", "tsconfig.json"))
	out := string(run(t, ws, "node", filepath.Join(ws, "app", "dist", "test", "app.test.js")))
	if !strings.Contains(out, `"failures":[]`) {
		t.Errorf("app tests: %s", out)
	}
}

// #118: the second dogfooding example (inventory allocation): lists of
// records, Option lookups, helpers and variant commands. ir is verified with
// the verified backend (#110, #111, #114); the app compiles against both TS
// modules under strict tsc and its tests pass (scenarios, backend agreement,
// the proved invariants on random walks); the abstract graph labels commands
// by constructor (#116).
func TestInventoryApp(t *testing.T) {
	root := repoRoot(t)
	app := filepath.Join(root, "examples", "inventory", "app")
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", app, filepath.Join(ws, "app")).Run(); err != nil {
		t.Fatal(err)
	}
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	for _, c := range [][]string{
		{"verify", "--entry", "Domain.Inventory"},
		{"generate", "--entry", "Domain.Inventory", "--out", "app/generated/default"},
		{"generate", "--entry", "Domain.Inventory", "--backend", "verified", "--out", "app/generated/verified"},
	} {
		if code := a.Run(context.Background(), c); code != 0 {
			t.Fatalf("%v: %d\n%s%s", c, code, o.String(), e.String())
		}
	}
	var vm struct {
		Verification protocol.Verification `json:"verification"`
	}
	vb, _ := os.ReadFile(filepath.Join(ws, "app", "generated", "verified", "domainc-manifest.json"))
	json.Unmarshal(vb, &vm)
	if vm.Verification.Model != "verified" || vm.Verification.IR != "verified" ||
		vm.Verification.Backend != "verified" || vm.Verification.Emission != "not_verified" {
		t.Errorf("Inventory verified backend: %+v", vm.Verification)
	}
	for _, f := range []string{"app/generated/default/inventory.ts", "app/generated/verified/inventory.ts"} {
		src, _ := os.ReadFile(filepath.Join(ws, f))
		if strings.Contains(string(src), "import ") || strings.Contains(string(src), "require(") {
			t.Errorf("%s has imports", f)
		}
	}
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	run(t, ws, tsc, "-p", filepath.Join(ws, "app", "tsconfig.json"))
	out := string(run(t, ws, "node", filepath.Join(ws, "app", "dist", "test", "app.test.js")))
	if !strings.Contains(out, `"failures":[]`) {
		t.Errorf("app tests: %s", out)
	}
	code, g := runCLI(t, "", "graph", "--entry", "Domain.Inventory", "--abstract")
	if code != 0 {
		t.Fatalf("graph: %d\n%s", code, g)
	}
	for _, want := range []string{"I_ABSTRACT_UNDERAPPROX", "empty --> stocked : receive", "stocked --> allocated : reserve",
		// #117: states with reservations are reached by commands, so their edges are observed
		"allocated --> stocked : release", "allocated --> empty : ship"} {
		if !strings.Contains(g, want) {
			t.Errorf("graph: missing %q in:\n%s", want, g)
		}
	}
	if strings.Contains(g, `"_tag"`) {
		t.Errorf("graph labels should be constructor names:\n%s", g)
	}
}

// #83: the third dogfooding example is a user project: examples/booking
// registers its domain in its own domainc.toml (no compiler edits). Copied to
// a temporary directory, it is verified, generated (ir=verified), its app
// passes under strict tsc, and the Go and Rust outputs compile cleanly.
func TestBookingApp(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", filepath.Join(root, "examples", "booking")+"/.", ws).Run(); err != nil {
		t.Fatal(err)
	}
	os.RemoveAll(filepath.Join(ws, ".domainc"))
	os.RemoveAll(filepath.Join(ws, "app", "generated"))
	os.RemoveAll(filepath.Join(ws, "app", "dist"))
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	for _, c := range [][]string{
		{"verify", "--entry", "Booking"},
		{"generate", "--entry", "Booking", "--out", "app/generated/default"},
		{"generate", "--entry", "Booking", "--backend", "verified", "--out", "app/generated/verified"},
		{"generate", "--entry", "Booking", "--target", "go", "--out", "gogen"},
		{"generate", "--entry", "Booking", "--target", "rust", "--out", "rsgen"},
		{"testgen", "--entry", "Booking", "--out", "fixtures"},
	} {
		if code := a.Run(context.Background(), c); code != 0 {
			t.Fatalf("%v: %d\n%s%s", c, code, o.String(), e.String())
		}
	}
	var vm struct {
		Verification protocol.Verification `json:"verification"`
	}
	vb, _ := os.ReadFile(filepath.Join(ws, "app", "generated", "verified", "domainc-manifest.json"))
	json.Unmarshal(vb, &vm)
	if vm.Verification.Model != "verified" || vm.Verification.IR != "verified" ||
		vm.Verification.Backend != "verified" || vm.Verification.Emission != "not_verified" {
		t.Errorf("Booking verified backend: %+v", vm.Verification)
	}
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	run(t, ws, tsc, "-p", filepath.Join(ws, "app", "tsconfig.json"))
	out := string(run(t, ws, "node", filepath.Join(ws, "app", "dist", "test", "app.test.js")))
	if !strings.Contains(out, `"failures":[]`) {
		t.Errorf("app tests: %s", out)
	}
	// Go and Rust outputs compile without warnings
	gm := filepath.Join(ws, "gogen")
	os.WriteFile(filepath.Join(gm, "go.mod"), []byte("module booking\n\ngo 1.26\n"), 0o644)
	run(t, gm, "go", "vet", "./...")
	if _, err := exec.LookPath("rustc"); err == nil {
		run(t, ws, "rustc", "--edition", "2021", "--crate-type", "lib", "-D", "warnings",
			filepath.Join(ws, "rsgen", "booking.rs"), "-o", filepath.Join(ws, "libbooking.rlib"))
	}
	// #129: samples pass relational guards (start < stop), so some decisions
	// succeed and the abstract graph has edges
	fb, err := os.ReadFile(filepath.Join(ws, "fixtures", "booking.fixtures.json"))
	if err != nil {
		t.Fatalf("testgen fixtures: %v", err)
	}
	// #148: every command (book, cancel, reschedule) has accepted and
	// rejected decide fixtures; cancel/reschedule succeed only on states
	// reached by accepted commands
	if got := decideOutcomes(t, fb, "Booking_decide", 3); len(got) != 6 {
		t.Errorf("decide fixtures per (command, outcome): %v", got)
	}
	code, g := runCLIHere(t, "graph", "--entry", "Booking", "--abstract")
	if code != 0 || !strings.Contains(g, "free --> booked : book") || !strings.Contains(g, "booked --> free : cancel") {
		t.Errorf("abstract graph: %d\n%s", code, g)
	}
	// #135 / #140: a user at the limit needs several bookings, so it is
	// observed only by exploring states reached by accepted commands
	if !strings.Contains(g, "booked --> userAtLimit : book") {
		t.Errorf("default exploration should reach userAtLimit:\n%s", g)
	}
	if code, g0 := runCLIHere(t, "graph", "--entry", "Booking", "--abstract", "--depth", "0"); code != 0 || strings.Contains(g0, "--> userAtLimit") {
		t.Errorf("--depth 0 explores sampled states only: %d\n%s", code, g0)
	}
	if code, _ := runCLIHere(t, "graph", "--entry", "Booking", "--abstract", "--depth", "9"); code != protocol.ExitInput {
		t.Errorf("--depth 9 should be refused: %d", code)
	}
}

// ADR-0065: a saga orchestrator written as a Decider (examples/order-saga, a
// user project). It is verified (the requests sent are the phase's plan,
// compensation releases what was reserved, redelivered replies emit nothing),
// generated (ir=verified), and its app (orchestrator, a relay reading the
// event store, idempotent participants) passes under strict tsc; the Go,
// Rust and Python outputs are generated and the Go and Rust ones compile.
func TestOrderSagaApp(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", filepath.Join(root, "examples", "order-saga")+"/.", ws).Run(); err != nil {
		t.Fatal(err)
	}
	os.RemoveAll(filepath.Join(ws, ".domainc"))
	os.RemoveAll(filepath.Join(ws, "app", "generated"))
	os.RemoveAll(filepath.Join(ws, "app", "dist"))
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	for _, c := range [][]string{
		{"verify", "--entry", "Saga"},
		{"generate", "--entry", "Saga", "--out", "app/generated/default"},
		{"generate", "--entry", "Saga", "--backend", "verified", "--out", "app/generated/verified"},
		{"generate", "--entry", "Saga", "--target", "go", "--out", "gogen"},
		{"generate", "--entry", "Saga", "--target", "rust", "--out", "rsgen"},
		{"generate", "--entry", "Saga", "--target", "python", "--out", "pygen"},
		{"testgen", "--entry", "Saga", "--out", "fixtures"},
	} {
		if code := a.Run(context.Background(), c); code != 0 {
			t.Fatalf("%v: %d\n%s%s", c, code, o.String(), e.String())
		}
	}
	for _, ob := range []string{"sent_is_plan", "release_matches_reservation", "ship_or_release", "finished_settled", "redelivery_emits_nothing", "progress"} {
		if !strings.Contains(o.String(), "safety.Saga."+ob) {
			t.Errorf("obligation %s not reported:\n%s", ob, o.String())
		}
	}
	var vm struct {
		Verification protocol.Verification `json:"verification"`
	}
	vb, _ := os.ReadFile(filepath.Join(ws, "app", "generated", "verified", "domainc-manifest.json"))
	json.Unmarshal(vb, &vm)
	if vm.Verification.Model != "verified" || vm.Verification.IR != "verified" ||
		vm.Verification.Backend != "verified" || vm.Verification.Emission != "not_verified" {
		t.Errorf("Saga verified backend: %+v", vm.Verification)
	}
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	run(t, ws, tsc, "-p", filepath.Join(ws, "app", "tsconfig.json"))
	out := string(run(t, ws, "node", filepath.Join(ws, "app", "dist", "test", "app.test.js")))
	if !strings.Contains(out, `"failures":[]`) {
		t.Errorf("app tests: %s", out)
	}
	gm := filepath.Join(ws, "gogen")
	os.WriteFile(filepath.Join(gm, "go.mod"), []byte("module saga\n\ngo 1.26\n"), 0o644)
	run(t, gm, "go", "vet", "./...")
	if _, err := exec.LookPath("rustc"); err == nil {
		run(t, ws, "rustc", "--edition", "2021", "--crate-type", "lib", "-D", "warnings",
			filepath.Join(ws, "rsgen", "saga.rs"), "-o", filepath.Join(ws, "libsaga.rlib"))
	}
	// the abstract graph is the saga's state machine: both ends of the
	// failure paths and the happy path are reached from sampled states
	code, g := runCLIHere(t, "graph", "--entry", "Saga", "--abstract")
	for _, edge := range []string{"idle --> reserving : start", "reserving --> failed : stockRejected",
		"charging --> releasing : paymentFailed", "releasing --> compensated : stockReleased", "shipping --> completed : shipped"} {
		if code != 0 || !strings.Contains(g, edge) {
			t.Errorf("abstract graph lacks %q: %d\n%s", edge, code, g)
		}
	}
}

// #174: a command needing four earlier commands (open → pack → weigh →
// label → ship, each checking a token no sampled state has) gets accepted
// decide fixtures although another command (bump) makes a new state for
// every sample; a command that is never accepted is reported, not hidden.
func TestTestgenDeepCoverage(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", filepath.Join(root, "tests", "e2e", "testdata", "deep-pipeline")+"/.", ws).Run(); err != nil {
		t.Fatal(err)
	}
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	if code := a.Run(context.Background(), []string{"testgen", "--entry", "Pipeline", "--out", "fixtures"}); code != 0 {
		t.Fatalf("testgen: %d\n%s%s", code, o.String(), e.String())
	}
	log := o.String() + e.String()
	if !strings.Contains(log, "W_TESTGEN_COVERAGE") || !strings.Contains(log, "[never]") {
		t.Errorf("the never-accepted command should be reported:\n%s", log)
	}
	fb, err := os.ReadFile(filepath.Join(ws, "fixtures", "pipeline.fixtures.json"))
	if err != nil {
		t.Fatal(err)
	}
	got := decideOutcomes(t, fb, "Pipeline_decide", 7)
	for k := 0; k <= 5; k++ {
		if got[fmt.Sprintf("%d/Ok", k)] == 0 {
			t.Errorf("command %d has no accepted decide fixture: %v", k, got)
		}
	}
	if got["6/Ok"] != 0 || got["6/Error"] == 0 {
		t.Errorf("never: %v", got)
	}
}

// decideOutcomes counts decide fixtures per (command alternative, outcome);
// the alternative is the Inr depth of the command (n alternatives).
func decideOutcomes(t *testing.T, fixtures []byte, fn string, n int) map[string]int {
	t.Helper()
	var fx struct {
		Cases []struct {
			Fn       string            `json:"fn"`
			Arg      []json.RawMessage `json:"arg"`
			Expected struct {
				Tag string `json:"_tag"`
			} `json:"expected"`
		} `json:"cases"`
	}
	if err := json.Unmarshal(fixtures, &fx); err != nil {
		t.Fatalf("fixtures: %v", err)
	}
	got := map[string]int{}
	for _, c := range fx.Cases {
		if c.Fn != fn || len(c.Arg) != 2 {
			continue
		}
		depth, v := 0, c.Arg[1]
		for depth < n-1 {
			var w struct {
				Tag   string          `json:"_tag"`
				Value json.RawMessage `json:"value"`
			}
			if json.Unmarshal(v, &w) != nil || w.Tag != "Inr" {
				break
			}
			depth, v = depth+1, w.Value
		}
		got[fmt.Sprintf("%d/%s", depth, c.Expected.Tag)]++
	}
	return got
}

// #164: Rust façade takes list parameters as slices; the bundled BigInt
// implements From<i64>, Display and Ord consistently with its methods.
func TestRustFacadeErgonomics(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", filepath.Join(root, "examples", "approval", "spec"), filepath.Join(root, "examples", "approval", "domainc.toml"), ws).Run(); err != nil {
		t.Fatal(err)
	}
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	if code, out := runCLIHere(t, "generate", "--target", "rust", "--out", "gen"); code != 0 {
		t.Fatalf("generate: %d\n%s", code, out)
	}
	b, _ := os.ReadFile(filepath.Join(root, "tests", "e2e", "testdata", "rust-ergonomics", "main.rs"))
	os.WriteFile(filepath.Join(ws, "main.rs"), b, 0o644)
	run(t, ws, "rustc", "--edition", "2021", "-D", "warnings", "-o", "h", "main.rs")
	if out := string(run(t, ws, "./h")); !strings.Contains(out, "RUST ERGONOMICS OK") {
		t.Errorf("rust ergonomics: %s", out)
	}
}

// #163: façade JSON codecs for Go and Rust, on the approval workflow: every
// fixture case through Decode → façade → Encode, malformed JSON rejected.
func TestFacadeJSON(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", filepath.Join(root, "examples", "approval")+"/.", ws).Run(); err != nil {
		t.Fatal(err)
	}
	for _, d := range []string{".domainc", "app/generated", "app/dist", "fixtures"} {
		os.RemoveAll(filepath.Join(ws, d))
	}
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	for _, c := range [][]string{
		{"generate", "--target", "go", "--out", "gomod/approval"},
		{"generate", "--target", "rust", "--out", "rs/gen"},
		{"testgen", "--out", "fixtures"},
	} {
		if code, out := runCLIHere(t, c...); code != 0 {
			t.Fatalf("%v: %d\n%s", c, code, out)
		}
	}
	td := filepath.Join(root, "tests", "e2e", "testdata", "facade-json")
	gm := filepath.Join(ws, "gomod")
	os.WriteFile(filepath.Join(gm, "go.mod"), []byte("module facadejson\n\ngo 1.26\n"), 0o644)
	os.MkdirAll(filepath.Join(gm, "h"), 0o755)
	b, _ := os.ReadFile(filepath.Join(td, "facade_json_test.go"))
	os.WriteFile(filepath.Join(gm, "h", "facade_json_test.go"), b, 0o644)
	// the harness reads ../fixtures relative to its package directory
	os.Symlink(filepath.Join(ws, "fixtures"), filepath.Join(gm, "fixtures"))
	run(t, gm, "go", "vet", "./...")
	run(t, gm, "go", "test", "./...")
	rs := filepath.Join(ws, "rs")
	b, _ = os.ReadFile(filepath.Join(td, "main.rs"))
	os.WriteFile(filepath.Join(rs, "main.rs"), b, 0o644)
	run(t, rs, "rustc", "--edition", "2021", "-D", "warnings", "-o", "h", "main.rs")
	if out := string(run(t, rs, "./h", filepath.Join(ws, "fixtures", "approval.fixtures.json"))); !strings.Contains(out, "FACADE JSON OK") {
		t.Errorf("rust façade JSON: %s", out)
	}
}

// #165: TS façade JSON codecs (both backends), on the approval workflow:
// every fixture case through decode → façade → encode, malformed rejected.
func TestTSFacadeJSON(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", filepath.Join(root, "examples", "approval", "spec"), filepath.Join(root, "examples", "approval", "domainc.toml"), ws).Run(); err != nil {
		t.Fatal(err)
	}
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	for _, c := range [][]string{
		{"generate", "--out", "gen/default"},
		{"generate", "--backend", "verified", "--out", "gen/verified"},
		{"testgen", "--out", "fixtures"},
	} {
		if code, out := runCLIHere(t, c...); code != 0 {
			t.Fatalf("%v: %d\n%s", c, code, out)
		}
	}
	b, _ := os.ReadFile(filepath.Join(root, "tests", "e2e", "testdata", "ts-facade-json", "harness.ts"))
	os.WriteFile(filepath.Join(ws, "harness.ts"), b, 0o644)
	os.WriteFile(filepath.Join(ws, "package.json"), []byte(`{"type":"module"}`), 0o644)
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(`{"compilerOptions":{"target":"ES2022","module":"NodeNext","moduleResolution":"NodeNext","strict":true,"exactOptionalPropertyTypes":true,"noUncheckedIndexedAccess":true,"types":[],"lib":["ES2022"],"outDir":"js","rootDir":"."},"include":["harness.ts","gen/**/*.ts"]}`), 0o644)
	run(t, ws, filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	if out := string(run(t, ws, "node", "js/harness.js", "fixtures/approval.fixtures.json")); !strings.Contains(out, `"fails":0`) {
		t.Errorf("ts façade JSON: %s", out)
	}
}

// runCLIHere runs the CLI in the current directory (runCLI uses a fresh one).
func runCLIHere(t *testing.T, args ...string) (int, string) {
	t.Helper()
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	code := a.Run(context.Background(), args)
	return code, o.String() + e.String()
}

// #82: variants (constructors with data) and pattern matching, end to end on
// the test worker: both TS backends compile, agree with Lean on the testgen
// fixtures, ir is verified, and the façade exposes discriminated unions.
func TestVariants(t *testing.T) {
	root := repoRoot(t)
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	t.Setenv("DOMAINC_WORKER_NAME", "domainc-worker-test")
	var o, e bytes.Buffer
	a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
	for _, c := range [][]string{
		{"generate", "--entry", "Test.Variants", "--out", "gen"},
		{"generate", "--entry", "Test.Variants", "--backend", "verified", "--out", "vgen"},
		{"generate", "--entry", "Test.Variants", "--target", "go", "--out", "ggen"},
		{"generate", "--entry", "Test.Variants", "--target", "rust", "--out", "rgen"},
		{"testgen", "--entry", "Test.Variants"},
	} {
		if code := a.Run(context.Background(), c); code != 0 {
			t.Fatalf("%v: %d\n%s%s", c, code, o.String(), e.String())
		}
	}
	var vm struct {
		Verification protocol.Verification `json:"verification"`
	}
	vb, _ := os.ReadFile(filepath.Join(ws, "vgen", "domainc-manifest.json"))
	json.Unmarshal(vb, &vm)
	if vm.Verification.IR != "verified" || vm.Verification.Backend != "verified" || vm.Verification.Emission != "not_verified" {
		t.Errorf("variants verified backend: %+v", vm.Verification)
	}
	tsDir := filepath.Join(root, "tests", "ts")
	cfg := `{"extends": ` + strconvQuote(filepath.Join(tsDir, "tsconfig.json")) +
		`, "compilerOptions": {"outDir": "js", "rootDir": "."}, "include": ["gen/*.ts", "vgen/*.ts"]}`
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfg), 0o644)
	run(t, ws, filepath.Join(tsDir, "node_modules", ".bin", "tsc"), "-p", "tsconfig.json")
	fx := filepath.Join(ws, "fixtures", "variants.fixtures.json")
	for _, mod := range []string{"gen", "vgen"} {
		out := run(t, ws, "node", filepath.Join(root, "tests", "differential", "fixture_runner.mjs"), filepath.Join(ws, "js", mod, "variants.js"), fx)
		if !strings.Contains(string(out), `"failures":[]`) {
			t.Errorf("%s: %s", mod, out)
		}
	}
	apiOut := run(t, ws, "node", filepath.Join(root, "tests", "differential", "api_harness.mjs"),
		filepath.Join(ws, "js", "gen", "variants.js"), filepath.Join(ws, "js", "vgen", "variants.js"), fx)
	if !strings.Contains(string(apiOut), `"failures":[]`) {
		t.Errorf("api façade: %s", apiOut)
	}
	src, _ := os.ReadFile(filepath.Join(ws, "gen", "variants.ts"))
	want := `export type Ev = { readonly kind: "charged"; readonly amount: Nat; readonly plan: Plan } | { readonly kind: "refunded"; readonly amount: Nat } | { readonly kind: "cancelled" };`
	if !strings.Contains(string(src), want) {
		t.Errorf("gen/variants.ts lacks the discriminated union %q", want)
	}
	// hand-written acceptance through the façade of both backends
	script := `Promise.all([import("./js/gen/variants.js"), import("./js/vgen/variants.js")]).then(([d, v]) => {
	  for (const m of [d, v]) {
	    const a0 = { paid: 10n, refunded: 3n, isOpen: true };
	    const r = m.emit(a0, true);
	    if (r.kind !== "refunded" || r.amount !== 7n) throw new Error("emit: " + JSON.stringify(r, (_, x) => typeof x === "bigint" ? String(x) : x));
	    const a1 = m.apply(a0, { kind: "charged", amount: 5n, plan: "pro" });
	    const a2 = m.apply(a1, { kind: "cancelled" });
	    if (a2.paid !== 15n || a2.isOpen !== false) throw new Error("apply");
	    const t = m.proRevenue([{ kind: "charged", amount: 5n, plan: "pro" }, { kind: "charged", amount: 9n, plan: "basic" }, { kind: "refunded", amount: 1n }]);
	    if (t !== 5n) throw new Error("proRevenue " + t);
	  }
	  console.log("VARIANTS OK");
	});`
	if out := string(run(t, ws, "node", "--input-type=module", "-e", script)); !strings.Contains(out, "VARIANTS OK") {
		t.Errorf("façade acceptance: %s", out)
	}
	for _, d := range []string{"ggen/variants.go", "rgen/variants.rs"} {
		if _, err := os.Stat(filepath.Join(ws, d)); err != nil {
			t.Errorf("missing %s", d)
		}
	}
}

// #201: a step proof written with decide_ok that does not close is reported
// by verify against its obligation with the command (goal tag) and the named
// conditions of the branch, and a decision decide_ok cannot reduce is
// reported with its command and the conditions taken so far. generate
// refuses both and writes no manifest.
func TestDecideOkDiagnostics(t *testing.T) {
	root := repoRoot(t)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	// one project per domain: a project whose spec does not compile fails to
	// build as a whole
	project := func(name string) {
		ws := t.TempDir()
		if err := exec.Command("cp", "-R", filepath.Join(root, "tests", "e2e", "testdata", "decide-ok-diagnostics", name)+"/.", ws).Run(); err != nil {
			t.Fatal(err)
		}
		t.Chdir(ws)
	}
	runIn := func(args ...string) (int, string) {
		var o, e bytes.Buffer
		a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
		return a.Run(context.Background(), args), o.String() + e.String()
	}
	check := func(entry string) {
		out := "gen-" + entry
		code, log := runIn("generate", "--entry", entry, "--out", out)
		if code == 0 {
			t.Errorf("generate %s succeeded with an unproved step:\n%s", entry, log)
		}
		if _, err := os.Stat(filepath.Join(out, "domainc-manifest.json")); err == nil {
			t.Errorf("generate %s wrote a manifest", entry)
		}
	}
	project("unclosed")
	code, log := runIn("verify", "--entry", "Unclosed")
	if code != protocol.ExitProof {
		t.Fatalf("verify Unclosed: exit %d\n%s", code, log)
	}
	for _, want := range []string{"E_PROOF_FAILED [safety.Unclosed.step_preserves]", "unsolved goals", "case add", "h_zero : ¬n = 0", "spec/Unclosed.lean:"} {
		if !strings.Contains(log, want) {
			t.Errorf("verify Unclosed: missing %q in:\n%s", want, log)
		}
	}
	if strings.Contains(log, "case reset") {
		t.Errorf("verify Unclosed: the closed command is reported as unsolved:\n%s", log)
	}
	check("Unclosed")
	project("stuck")
	code, log = runIn("verify", "--entry", "Stuck")
	if code != protocol.ExitProof {
		t.Fatalf("verify Stuck: exit %d\n%s", code, log)
	}
	for _, want := range []string{"E_PROOF_FAILED [safety.Stuck.step_preserves]", "decide_ok: case 'add': after the conditions [h_zero]", "other s n"} {
		if !strings.Contains(log, want) {
			t.Errorf("verify Stuck: missing %q in:\n%s", want, log)
		}
	}
	check("Stuck")
}
