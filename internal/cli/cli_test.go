package cli

import (
	"bytes"
	"context"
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
