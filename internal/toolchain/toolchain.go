// Package toolchain locates the prebuilt Lean worker. It never installs or
// updates Lean implicitly.
package toolchain

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

var ErrNotFound = errors.New("lean worker not found")

type Toolchain struct {
	CompilerDir string // directory containing lakefile.toml and lean-toolchain
	WorkerPath  string
	LeanPin     string // content of lean-toolchain
}

// Locate resolves the compiler directory from (in order) the explicit flag,
// $DOMAINC_COMPILER_DIR, or ./compiler.
func Locate(flagDir string) (*Toolchain, error) {
	dir := flagDir
	if dir == "" {
		dir = os.Getenv("DOMAINC_COMPILER_DIR")
	}
	if dir == "" {
		dir = "compiler"
	}
	abs, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	pin, err := os.ReadFile(filepath.Join(abs, "lean-toolchain"))
	if err != nil {
		return nil, fmt.Errorf("%w: %s/lean-toolchain: %v", ErrNotFound, abs, err)
	}
	name := "domainc-worker"
	// Test-only: DOMAINC_WORKER_NAME selects another executable built in the
	// same Lake project (e.g. domainc-worker-test with negative fixtures).
	if n := os.Getenv("DOMAINC_WORKER_NAME"); n != "" {
		if strings.ContainsAny(n, "/\\") || n == "." || n == ".." {
			return nil, fmt.Errorf("%w: invalid DOMAINC_WORKER_NAME %q", ErrNotFound, n)
		}
		name = n
	}
	w := filepath.Join(abs, ".lake", "build", "bin", name)
	fi, err := os.Stat(w)
	if err != nil || fi.IsDir() {
		return nil, fmt.Errorf("%w: %s (build it with `lake build` in %s)", ErrNotFound, w, abs)
	}
	return &Toolchain{CompilerDir: abs, WorkerPath: w, LeanPin: strings.TrimSpace(string(pin))}, nil
}
