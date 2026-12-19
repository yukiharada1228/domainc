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

// executable is replaced in tests.
var executable = os.Executable

// Locate resolves the compiler directory from (in order) the explicit flag or
// domainc.toml, $DOMAINC_COMPILER_DIR, ./compiler (only when it holds a
// lean-toolchain), and finally <real dir of the executable>/../compiler, the
// layout of an installed package (ADR-0039). An explicit location that is
// wrong is an error; it never falls through to another directory.
func Locate(flagDir string) (*Toolchain, error) {
	dir := flagDir
	if dir == "" {
		dir = os.Getenv("DOMAINC_COMPILER_DIR")
	}
	if dir == "" {
		dir = defaultDir()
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

// defaultDir picks ./compiler when it looks like a compiler directory, then
// the directory beside the installed executable, else ./compiler (so the
// error message names the conventional location).
func defaultDir() string {
	if fileExists(filepath.Join("compiler", "lean-toolchain")) {
		return "compiler"
	}
	if exe, err := executable(); err == nil {
		if real, err := filepath.EvalSymlinks(exe); err == nil {
			beside := filepath.Join(filepath.Dir(filepath.Dir(real)), "compiler")
			if fileExists(filepath.Join(beside, "lean-toolchain")) {
				return beside
			}
		}
	}
	return "compiler"
}

func fileExists(p string) bool {
	fi, err := os.Stat(p)
	return err == nil && !fi.IsDir()
}
