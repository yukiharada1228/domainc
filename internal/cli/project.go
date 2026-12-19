package cli

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/yukiharada1228/domainc/internal/config"
	"github.com/yukiharada1228/domainc/internal/protocol"
	"github.com/yukiharada1228/domainc/internal/toolchain"
)

// BuildDir is where project-side Lean modules are compiled (#83).
const BuildDir = ".domainc/build"

const trustGuidance = `project-side domains run the project's Lean code (Lean macros and
elaborators can execute arbitrary code while compiling). domainc does this
only after an explicit opt-in. If you trust this repository, add to
domainc.toml:

  [trust]
  run_project_lean = true

(see docs/adr/0033-project-side-domains.md)`

// prepareProject compiles the project's Lean sources with the compiler's
// pinned toolchain and returns the request's "project" parameter. Without
// the opt-in it refuses before running anything. The build directory is
// recreated on every call, so no pre-existing .olean is ever loaded.
func (a *App) prepareProject(ctx context.Context, c common, tc *toolchain.Toolchain, d config.Domain, method string) (map[string]any, int) {
	if a.untrusted(c, d.Name) {
		return nil, protocol.ExitInput
	}
	root, err := os.Getwd()
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return nil, protocol.ExitInput
	}
	build := filepath.Join(root, BuildDir)
	lib := filepath.Join(build, "lib", "lean")
	if err := os.RemoveAll(build); err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return nil, protocol.ExitInput
	}
	if err := os.MkdirAll(lib, 0o755); err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return nil, protocol.ExitInput
	}
	leanBin, err := leanBinary(ctx, tc.CompilerDir)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return nil, protocol.ExitToolchain
	}
	leanPath := filepath.Join(tc.CompilerDir, ".lake", "build", "lib", "lean") + string(os.PathListSeparator) + lib
	// configured domains in order, up to the requested one (a domain may
	// import an earlier one; a broken later domain does not block it)
	for _, dd := range c.cfg.Domains {
		src := filepath.Join(root, filepath.FromSlash(dd.Source))
		if _, err := os.Stat(src); err != nil {
			fmt.Fprintf(a.Stderr, "error E_SOURCE: %s: %v\n", dd.Source, err)
			return nil, protocol.ExitInput
		}
		base := filepath.Join(append([]string{lib}, strings.Split(dd.Module, ".")...)...)
		if err := os.MkdirAll(filepath.Dir(base), 0o755); err != nil {
			fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
			return nil, protocol.ExitInput
		}
		cmd := exec.CommandContext(ctx, leanBin, src, "-o", base+".olean", "-i", base+".ilean")
		cmd.Dir = root
		cmd.Env = append(os.Environ(), "LEAN_PATH="+leanPath)
		out, err := cmd.CombinedOutput()
		if err != nil {
			// #134: `verify` of the requested domain re-elaborates its source in
			// the worker, which attributes the errors to obligations
			if method == "verify" && dd.Name == d.Name {
				return map[string]any{"trust": true, "entry": d, "lib": lib, "root": root, "compiled": false}, protocol.ExitOK
			}
			fmt.Fprintf(a.Stderr, "%s", out)
			fmt.Fprintf(a.Stderr, "error E_PROJECT_BUILD: compiling %s failed: %v\n", dd.Source, err)
			return nil, protocol.ExitInput
		}
		if dd.Name == d.Name {
			break
		}
	}
	return map[string]any{"trust": true, "entry": d, "lib": lib, "root": root}, protocol.ExitOK
}

// untrusted reports (and explains) a project-side entry without the opt-in;
// callers stop before running or writing anything.
func (a *App) untrusted(c common, entry string) bool {
	if _, found := c.cfg.FindDomain(entry); !found || c.cfg.TrustProjectLean {
		return false
	}
	fmt.Fprintf(a.Stderr, "error E_PROJECT_LEAN_NOT_TRUSTED: entry %q is a project-side domain; %s\n", entry, trustGuidance)
	return true
}

// leanBinary is the `lean` of the toolchain pinned by the compiler directory
// (elan honours its lean-toolchain when run there).
func leanBinary(ctx context.Context, compilerDir string) (string, error) {
	cmd := exec.CommandContext(ctx, "lean", "--print-prefix")
	cmd.Dir = compilerDir
	out, err := cmd.Output()
	if err != nil {
		return "", fmt.Errorf("cannot locate the Lean toolchain of %s: %v", compilerDir, err)
	}
	return filepath.Join(strings.TrimSpace(string(out)), "bin", "lean"), nil
}
