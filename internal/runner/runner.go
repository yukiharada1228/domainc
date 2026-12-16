// Package runner starts the Lean worker as a subprocess (one request per
// process) without a shell, enforcing timeout, cancellation and output limits.
package runner

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os/exec"
	"time"

	"github.com/yukiharada1228/domainc/internal/protocol"
)

type Config struct {
	WorkerPath string
	Args       []string
	Dir        string
	Env        []string // nil inherits the current environment
	Timeout    time.Duration
	MaxStdout  int64
	MaxStderr  int64
}

var (
	ErrTimeout     = errors.New("worker timed out")
	ErrCanceled    = errors.New("worker canceled")
	ErrOutputLimit = errors.New("worker output exceeded limit")
	ErrWorkerExit  = errors.New("worker exited abnormally")
	ErrStart       = errors.New("worker could not be started")
)

// limitedBuffer records at most max bytes and flags overflow.
type limitedBuffer struct {
	buf      bytes.Buffer
	max      int64
	overflow bool
}

func (l *limitedBuffer) Write(p []byte) (int, error) {
	room := l.max - int64(l.buf.Len())
	if int64(len(p)) > room {
		if room > 0 {
			l.buf.Write(p[:room])
		}
		l.overflow = true
		return len(p), nil
	}
	return l.buf.Write(p)
}

type Result struct {
	Response *protocol.Response
	Stderr   []byte
}

// Run sends req to a fresh worker process and decodes its single response.
func Run(ctx context.Context, cfg Config, req protocol.Request) (*Result, error) {
	if cfg.Timeout <= 0 {
		cfg.Timeout = 5 * time.Minute
	}
	if cfg.MaxStdout <= 0 {
		cfg.MaxStdout = 16 << 20
	}
	if cfg.MaxStderr <= 0 {
		cfg.MaxStderr = 1 << 20
	}
	in, err := json.Marshal(req)
	if err != nil {
		return nil, fmt.Errorf("encode request: %w", err)
	}
	ctx, cancel := context.WithTimeout(ctx, cfg.Timeout)
	defer cancel()
	// exec.CommandContext runs the binary directly: no shell is involved.
	cmd := exec.CommandContext(ctx, cfg.WorkerPath, cfg.Args...)
	cmd.Dir = cfg.Dir
	cmd.Env = cfg.Env
	cmd.Stdin = bytes.NewReader(in)
	stdout := &limitedBuffer{max: cfg.MaxStdout}
	stderr := &limitedBuffer{max: cfg.MaxStderr}
	cmd.Stdout = stdout
	cmd.Stderr = stderr
	cmd.WaitDelay = 2 * time.Second
	runErr := cmd.Run()
	res := &Result{Stderr: stderr.buf.Bytes()}
	switch {
	case errors.Is(ctx.Err(), context.DeadlineExceeded):
		return res, ErrTimeout
	case errors.Is(ctx.Err(), context.Canceled):
		return res, ErrCanceled
	}
	if stdout.overflow {
		return res, ErrOutputLimit
	}
	if runErr != nil {
		var ee *exec.ExitError
		if errors.As(runErr, &ee) {
			return res, fmt.Errorf("%w: %v", ErrWorkerExit, runErr)
		}
		return res, fmt.Errorf("%w: %v", ErrStart, runErr)
	}
	resp, err := protocol.DecodeResponse(stdout.buf.Bytes(), req.ID)
	if err != nil {
		return res, err
	}
	res.Response = resp
	return res, nil
}
