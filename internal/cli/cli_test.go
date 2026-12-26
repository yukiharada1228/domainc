package cli

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"testing"

	"github.com/yukiharada1228/domainc/internal/fakeworker"
	"github.com/yukiharada1228/domainc/internal/toolchain"
)

func TestMain(m *testing.M) {
	fakeworker.MaybeRun()
	os.Exit(m.Run())
}

func app(t *testing.T, mode string) (*App, *bytes.Buffer, *bytes.Buffer) {
	t.Setenv(fakeworker.EnvMode, mode)
	exe, _ := os.Executable()
	var o, e bytes.Buffer
	return &App{Stdout: &o, Stderr: &e, Locate: func(string) (*toolchain.Toolchain, error) {
		return &toolchain.Toolchain{CompilerDir: t.TempDir(), WorkerPath: exe}, nil
	}}, &o, &e
}

func chdir(t *testing.T) string {
	d := t.TempDir()
	t.Chdir(d)
	return d
}

func TestExitCodes(t *testing.T) {
	cases := []struct {
		mode string
		args []string
		want int
	}{
		{"ok", []string{"version"}, 0},
		{"ok", []string{"check", "--entry", "X"}, 0},
		{"ok", []string{"check"}, 1},
		{"ok", []string{"nope"}, 1},
		{"ok", []string{}, 1},
		{"proof_failed", []string{"check", "--entry", "X"}, 2},
		{"extra_stdout", []string{"check", "--entry", "X"}, 4},
		{"crash", []string{"check", "--entry", "X"}, 4},
		{"ok", []string{"generate", "--entry", "X", "--out", "../escape"}, 1},
		{"ok", []string{"generate", "--entry", "X", "--out", "/abs"}, 1},
		{"escape", []string{"generate", "--entry", "X", "--out", "gen"}, 4},
		{"extra_file", []string{"generate", "--entry", "X", "--out", "gen"}, 4},
		{"symlink", []string{"generate", "--entry", "X", "--out", "gen"}, 4},
		{"subdir", []string{"generate", "--entry", "X", "--out", "gen"}, 4},
		{"verified_but_rejected", []string{"check", "--entry", "X"}, 4},
		{"ok_unverified", []string{"generate", "--entry", "X", "--out", "gen"}, 4},
	}
	for _, c := range cases {
		chdir(t)
		a, _, e := app(t, c.mode)
		if got := a.Run(context.Background(), c.args); got != c.want {
			t.Errorf("%s %v: exit %d want %d; stderr=%s", c.mode, c.args, got, c.want, e)
		}
	}
}

func TestGenerateFailureKeepsExisting(t *testing.T) {
	d := chdir(t)
	a, _, _ := app(t, "ok")
	if code := a.Run(context.Background(), []string{"generate", "--entry", "X", "--out", "gen"}); code != 0 {
		t.Fatalf("exit %d", code)
	}
	before, _ := os.ReadFile(filepath.Join(d, "gen", "order.ts"))
	a2, _, _ := app(t, "proof_failed")
	if code := a2.Run(context.Background(), []string{"generate", "--entry", "X", "--out", "gen"}); code != 2 {
		t.Fatalf("exit %d", code)
	}
	after, _ := os.ReadFile(filepath.Join(d, "gen", "order.ts"))
	if !bytes.Equal(before, after) || len(before) == 0 {
		t.Fatal("existing artifact changed after failed generation")
	}
	ents, _ := os.ReadDir(filepath.Join(d, "gen"))
	for _, e := range ents {
		if e.Name() != "order.ts" && e.Name() != "domainc-manifest.json" {
			t.Errorf("leftover %s", e.Name())
		}
	}
}

func TestGenerateRefusesHandwritten(t *testing.T) {
	d := chdir(t)
	os.MkdirAll(filepath.Join(d, "gen"), 0o755)
	os.WriteFile(filepath.Join(d, "gen", "order.ts"), []byte("mine"), 0o644)
	a, _, _ := app(t, "ok")
	if code := a.Run(context.Background(), []string{"generate", "--entry", "X", "--out", "gen"}); code != 1 {
		t.Fatalf("exit %d", code)
	}
	if b, _ := os.ReadFile(filepath.Join(d, "gen", "order.ts")); string(b) != "mine" {
		t.Fatal("handwritten file overwritten")
	}
}

func TestInitAndConfig(t *testing.T) {
	d := chdir(t)
	a, o, e := app(t, "ok")
	if code := a.Run(context.Background(), []string{"init", "--entry", "X.Y"}); code != 0 {
		t.Fatalf("init: %d %s", code, e)
	}
	if !bytes.Contains(o.Bytes(), []byte("wrote domainc.toml")) {
		t.Error(o.String())
	}
	b, _ := os.ReadFile(filepath.Join(d, "domainc.toml"))
	if code := a.Run(context.Background(), []string{"init"}); code != 1 {
		t.Error("init must refuse to overwrite")
	}
	if b2, _ := os.ReadFile(filepath.Join(d, "domainc.toml")); !bytes.Equal(b, b2) {
		t.Error("domainc.toml modified")
	}
	// entry comes from the config file
	if code := a.Run(context.Background(), []string{"check"}); code != 0 {
		t.Errorf("check with config entry: %d %s", code, e)
	}
	// an invalid config is an input error for commands that need it
	os.WriteFile(filepath.Join(d, "domainc.toml"), []byte("[project]\nunknown = 1\n"), 0o644)
	e.Reset()
	if code := a.Run(context.Background(), []string{"check"}); code != 1 {
		t.Errorf("invalid config: exit %d", code)
	}
	if !bytes.Contains(e.Bytes(), []byte("unknown key")) {
		t.Error(e.String())
	}
}

// #175: the manifest records the worker's warnings (not its info
// diagnostics), and a generation without warnings writes no diagnostics key.
func TestManifestRecordsWarnings(t *testing.T) {
	d := chdir(t)
	a, _, _ := app(t, "ok_warning")
	if code := a.Run(context.Background(), []string{"generate", "--entry", "X", "--out", "gen"}); code != 0 {
		t.Fatalf("exit %d", code)
	}
	var m struct {
		Diagnostics []struct{ Code, Severity, Message string } `json:"diagnostics"`
	}
	b, _ := os.ReadFile(filepath.Join(d, "gen", "domainc-manifest.json"))
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Diagnostics) != 1 || m.Diagnostics[0].Code != "W_IR_NOT_VALIDATED" || m.Diagnostics[0].Severity != "warning" ||
		!bytes.Contains([]byte(m.Diagnostics[0].Message), []byte("failed for Domain.X.evolve")) {
		t.Errorf("manifest diagnostics: %+v", m.Diagnostics)
	}
	a2, _, _ := app(t, "ok")
	if code := a2.Run(context.Background(), []string{"generate", "--entry", "X", "--out", "plain"}); code != 0 {
		t.Fatalf("exit %d", code)
	}
	if p, _ := os.ReadFile(filepath.Join(d, "plain", "domainc-manifest.json")); bytes.Contains(p, []byte(`"diagnostics"`)) {
		t.Errorf("no warnings, but diagnostics written:\n%s", p)
	}
}

// ADR-0047: `--arch clean` is passed to the worker, its nested artifacts are
// published and recorded; without the flag nested artifacts stay refused.
func TestGenerateLayout(t *testing.T) {
	d := chdir(t)
	t.Setenv("FAKE_WORKER_USECASES", "submit cancel")
	a, _, e := app(t, "layout")
	if code := a.Run(context.Background(), []string{"generate", "--entry", "X", "--out", "flat"}); code != 4 {
		t.Fatalf("nested artifacts without --arch: exit %d\n%s", code, e.String())
	}
	if es, _ := os.ReadDir(filepath.Join(d, "flat")); len(es) != 0 {
		t.Errorf("a refused generation left files: %v", es)
	}
	if code := a.Run(context.Background(), []string{"generate", "--entry", "X", "--arch", "clean", "--out", "gen"}); code != 0 {
		t.Fatalf("exit %d\n%s", code, e.String())
	}
	var m struct {
		Arch      string `json:"arch"`
		Artifacts []struct{ Path string }
	}
	b, _ := os.ReadFile(filepath.Join(d, "gen", "domainc-manifest.json"))
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if m.Arch != "clean" || len(m.Artifacts) != 4 {
		t.Errorf("manifest: %+v", m)
	}
	for _, f := range []string{"domain/order.ts", "main.ts", "application/usecases/submit.ts", "application/usecases/cancel.ts"} {
		c, err := os.ReadFile(filepath.Join(d, "gen", filepath.FromSlash(f)))
		if err != nil || !bytes.Contains(c, []byte("arch=clean")) {
			t.Errorf("%s: %v %q (the worker must receive params.arch)", f, err, c)
		}
	}
	// a hand-written adapter beside the generated files survives regeneration;
	// the file of a removed use case does not
	mine := filepath.Join(d, "gen", "application", "usecases", "mine.ts")
	os.WriteFile(mine, []byte("mine"), 0o644)
	t.Setenv("FAKE_WORKER_USECASES", "submit")
	a2, _, e2 := app(t, "layout")
	if code := a2.Run(context.Background(), []string{"generate", "--entry", "X", "--arch", "clean", "--out", "gen"}); code != 0 {
		t.Fatalf("exit %d\n%s", code, e2.String())
	}
	if _, err := os.Stat(filepath.Join(d, "gen", "application", "usecases", "cancel.ts")); err == nil {
		t.Errorf("the file of a removed use case was kept")
	}
	if c, _ := os.ReadFile(mine); string(c) != "mine" {
		t.Errorf("a hand-written file was touched: %q", c)
	}
	// no staging directory is left behind
	es, _ := os.ReadDir(filepath.Join(d, "gen"))
	for _, x := range es {
		if x.Name() != "domain" && x.Name() != "application" && x.Name() != "main.ts" && x.Name() != "domainc-manifest.json" {
			t.Errorf("unexpected entry in the output: %s", x.Name())
		}
	}
}
