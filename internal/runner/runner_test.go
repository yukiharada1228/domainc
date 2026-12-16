package runner

import (
	"context"
	"errors"
	"os"
	"testing"
	"time"

	"github.com/yukiharada1228/domainc/internal/fakeworker"
	"github.com/yukiharada1228/domainc/internal/protocol"
)

func TestMain(m *testing.M) {
	fakeworker.MaybeRun()
	os.Exit(m.Run())
}

func run(t *testing.T, ctx context.Context, mode string, cfg Config) (*Result, error) {
	t.Helper()
	t.Setenv(fakeworker.EnvMode, mode)
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	cfg.WorkerPath = exe
	return Run(ctx, cfg, protocol.Request{Version: 1, ID: "req-1", Method: "check", Params: map[string]any{}})
}

func TestRunOK(t *testing.T) {
	r, err := run(t, context.Background(), "ok", Config{})
	if err != nil || r.Response.Status != "ok" {
		t.Fatalf("%v %+v", err, r)
	}
}

func TestRunErrors(t *testing.T) {
	cases := []struct {
		mode string
		cfg  Config
		want error
	}{
		{"extra_stdout", Config{}, protocol.ErrProtocol},
		{"bad_json", Config{}, protocol.ErrProtocol},
		{"wrong_id", Config{}, protocol.ErrProtocol},
		{"unknown_field", Config{}, protocol.ErrProtocol},
		{"sleep", Config{Timeout: 300 * time.Millisecond}, ErrTimeout},
		{"big", Config{MaxStdout: 1024}, ErrOutputLimit},
		{"crash", Config{}, ErrWorkerExit},
	}
	for _, c := range cases {
		_, err := run(t, context.Background(), c.mode, c.cfg)
		if !errors.Is(err, c.want) {
			t.Errorf("%s: got %v want %v", c.mode, err, c.want)
		}
	}
}

func TestRunCrashKeepsStderr(t *testing.T) {
	r, err := run(t, context.Background(), "crash", Config{})
	if !errors.Is(err, ErrWorkerExit) || string(r.Stderr) != "boom\n" {
		t.Fatalf("%v %q", err, r.Stderr)
	}
}

func TestRunCancel(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	go func() { time.Sleep(200 * time.Millisecond); cancel() }()
	start := time.Now()
	_, err := run(t, ctx, "sleep", Config{})
	if !errors.Is(err, ErrCanceled) {
		t.Fatalf("got %v", err)
	}
	if time.Since(start) > 5*time.Second {
		t.Fatal("cancel did not stop worker promptly")
	}
}

func TestRunMissingBinary(t *testing.T) {
	_, err := Run(context.Background(), Config{WorkerPath: "/nonexistent/worker"}, protocol.Request{Version: 1, ID: "x"})
	if !errors.Is(err, ErrStart) {
		t.Fatalf("got %v", err)
	}
}
