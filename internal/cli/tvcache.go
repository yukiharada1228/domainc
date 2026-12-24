package cli

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/yukiharada1228/domainc/internal/config"
	"github.com/yukiharada1228/domainc/internal/protocol"
	"github.com/yukiharada1228/domainc/internal/tvcache"
)

// tvCacheSession is the translation-validation cache for one
// `generate --backend verified` (ADR-0043). A nil session means the cache is
// off for this run.
type tvCacheSession struct {
	dir    string
	key    string
	inputs tvcache.Inputs
	// work holds the file the worker writes the proof terms of a new
	// success to (#217); removed by close
	work string
}

func (s *tvCacheSession) close() {
	if s != nil && s.work != "" {
		os.RemoveAll(s.work)
	}
}

// leanVersion is replaced in tests.
var leanVersion = func(ctx context.Context, compilerDir string) (string, error) {
	bin, err := leanBinary(ctx, compilerDir)
	if err != nil {
		return "", err
	}
	out, err := exec.CommandContext(ctx, bin, "--version").Output()
	if err != nil {
		return "", fmt.Errorf("lean --version: %v", err)
	}
	return strings.TrimSpace(string(out)), nil
}

// tvCacheInputs collects what a validation result depends on. params are the
// request parameters that select what is generated (never the staging dir).
func (a *App) tvCacheInputs(ctx context.Context, c common, params map[string]any) (tvcache.Inputs, error) {
	tc, err := a.Locate(c.compilerDir)
	if err != nil {
		return tvcache.Inputs{}, err
	}
	exe, err := os.Executable()
	if err != nil {
		return tvcache.Inputs{}, err
	}
	lv, err := leanVersion(ctx, tc.CompilerDir)
	if err != nil {
		return tvcache.Inputs{}, err
	}
	cfgBytes, err := os.ReadFile(config.FileName)
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return tvcache.Inputs{}, err
	}
	in := tvcache.Inputs{
		ProtocolVersion: protocol.Version,
		DomaincExe:      exe,
		Worker:          tc.WorkerPath,
		CompilerLib:     filepath.Join(tc.CompilerDir, ".lake", "build", "lib", "lean"),
		LeanPin:         tc.LeanPin,
		LeanVersion:     lv,
		Config:          cfgBytes,
		Params:          params,
	}
	// every configured project-side source: a domain can import an earlier one
	for _, d := range c.cfg.Domains {
		in.Sources = append(in.Sources, tvcache.File{Name: d.Source, Path: filepath.FromSlash(d.Source)})
	}
	return in, nil
}

// openTVCache prepares the cache for a run, or returns nil (cache off) after
// explaining why on stderr. It never fails the run.
func (a *App) openTVCache(ctx context.Context, c common, params map[string]any) *tvCacheSession {
	dir, err := tvcache.Dir()
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: warning: translation-validation cache off: %v\n", err)
		return nil
	}
	in, err := a.tvCacheInputs(ctx, c, params)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: warning: translation-validation cache off: %v\n", err)
		return nil
	}
	key, err := tvcache.Key(in)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: warning: translation-validation cache off: %v\n", err)
		return nil
	}
	return &tvCacheSession{dir: dir, key: key, inputs: in}
}

// tvCacheRequest is the request's "tvCache" parameter: where the worker
// writes the proof terms of a new success, and the stored validation source
// and proof terms when there is an intact entry for the key.
func (a *App) tvCacheRequest(s *tvCacheSession) map[string]any {
	p := map[string]any{}
	if w, err := os.MkdirTemp("", "domainc-tvcache-"); err == nil {
		s.work = w
		p["saveProofs"] = filepath.Join(w, "proofs")
	}
	src, proofs, found, err := tvcache.Lookup(s.dir, s.key)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: warning: translation-validation cache entry not used (validating again): %v\n", err)
		return p
	}
	if found {
		p["source"] = src
		p["proofs"] = proofs
	}
	return p
}

// finish reports the cache outcome and stores a new success. It returns an
// error when the inputs changed while the worker ran: the result then
// belongs to no single input and must not be published.
func (a *App) tvCacheFinish(ctx context.Context, s *tvCacheSession, r *protocol.Response) error {
	again, err := tvcache.Key(s.inputs)
	if err != nil || again != s.key {
		return fmt.Errorf("the inputs of generation (sources, domainc.toml or the compiler) changed while it ran; run it again")
	}
	// the full key names the entry file (<cache dir>/<key>.json)
	if r.TVCache == nil {
		fmt.Fprintf(a.Stderr, "domainc: translation validation: not reached (cache key %s)\n", s.key)
		return nil
	}
	switch r.TVCache.Status {
	case "hit":
		fmt.Fprintf(a.Stderr, "domainc: translation validation: reused from cache, proofs re-checked by the kernel (key %s)\n", s.key)
	case "miss":
		if r.TVCache.Reason != "" {
			fmt.Fprintf(a.Stderr, "domainc: warning: cached proofs not used (validating again): %s\n", r.TVCache.Reason)
		}
		fmt.Fprintf(a.Stderr, "domainc: translation validation: validated (cache miss, key %s)\n", s.key)
		if r.Status == protocol.StatusOK && r.Verification.IR == "verified" && r.TVCache.Source != "" && s.work != "" {
			if err := tvcache.Store(s.dir, s.key, r.TVCache.Source, filepath.Join(s.work, "proofs")); err != nil {
				fmt.Fprintf(a.Stderr, "domainc: warning: translation-validation cache not written: %v\n", err)
			}
		}
	}
	return nil
}

// cacheCmd: `domainc cache clean`.
func (a *App) cacheCmd(args []string) int {
	if len(args) != 1 || args[0] != "clean" {
		fmt.Fprintln(a.Stderr, "usage: domainc cache clean")
		return protocol.ExitInput
	}
	dir, err := tvcache.Dir()
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitInternal
	}
	n, err := tvcache.Clean(dir)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitInternal
	}
	fmt.Fprintf(a.Stdout, "removed %d cached translation validation(s) from %s\n", n, dir)
	return protocol.ExitOK
}
