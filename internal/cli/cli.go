// Package cli implements the domainc command line. It transports requests
// to the Lean worker and publishes results; it holds no business semantics
// and never decides verification status itself.
package cli

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/yukiharada1228/domainc/internal/config"
	"sync/atomic"
	"time"

	"github.com/yukiharada1228/domainc/internal/project"
	"github.com/yukiharada1228/domainc/internal/protocol"
	"github.com/yukiharada1228/domainc/internal/runner"
	"github.com/yukiharada1228/domainc/internal/sarif"
	"github.com/yukiharada1228/domainc/internal/toolchain"
)

// Version of the Go CLI.
const Version = "0.2.0"

type App struct {
	Stdout, Stderr io.Writer
	// Locate is overridable for tests (fake worker).
	Locate func(dir string) (*toolchain.Toolchain, error)
}

func New() *App {
	return &App{Stdout: os.Stdout, Stderr: os.Stderr, Locate: toolchain.Locate}
}

const usage = `usage: domainc <command> [flags]

commands:
  version                       print CLI, protocol and compiler versions
  doctor                        check the Lean toolchain pin, lake, worker and protocol
  init     [--entry NAME] [--compiler-dir DIR]
                                write domainc.toml (never overwrites)
  check    --entry NAME         type/proof check a registered entry (compiled)
  verify   --entry NAME         re-elaborate the entry's source; report failed
                                obligations with their unsolved goals
  explore  --entry NAME [--max-states N]
                                bounded reachability from the initial state; shortest
                                counterexample for the entry's invariant checker
                                (exit 5 when the bound is reached: inconclusive)
  graph    --entry NAME [--abstract [--depth N] [--max-states M]]
                                Mermaid state diagram (exact for finite machines; with
                                --abstract: observed transitions only, no reachability claim;
                                states reached by accepted commands are explored N rounds,
                                default 2, at most M states, default 256)
  testgen  --entry NAME [--out fixtures] [--runtime]
                                fixtures (decimal-string bigints) with expected results
                                from the Lean reference semantics
  generate --entry NAME --target typescript|python|go|rust --out DIR [--arch clean]
                                generate code after the verification gate
                                (--arch clean: the pure logic as the domain layer with use
                                cases, ports, controller and presenter around it; targets
                                typescript and python, ADR-0047)
                                (--backend verified reuses a cached identical translation
                                validation; --no-cache validates again, ADR-0043)
  cache clean                   remove the translation-validation cache
                                ($DOMAINC_CACHE_DIR or <user cache dir>/domainc/tv)
`

func (a *App) Run(ctx context.Context, args []string) int {
	if len(args) == 0 {
		fmt.Fprint(a.Stderr, usage)
		return protocol.ExitInput
	}
	switch args[0] {
	case "version":
		return a.version(ctx, args[1:])
	case "doctor":
		return a.doctor(ctx, args[1:])
	case "init":
		return a.initCmd(args[1:])
	case "check":
		return a.check(ctx, args[1:], "check")
	case "verify":
		return a.check(ctx, args[1:], "verify")
	case "generate":
		return a.publishCmd(ctx, args[1:], "generate")
	case "explore":
		return a.explore(ctx, args[1:])
	case "testgen":
		return a.publishCmd(ctx, args[1:], "testgen")
	case "graph":
		return a.graph(ctx, args[1:])
	case "cache":
		return a.cacheCmd(args[1:])
	case "-h", "--help", "help":
		fmt.Fprint(a.Stdout, usage)
		return protocol.ExitOK
	default:
		fmt.Fprintf(a.Stderr, "domainc: unknown command %q\n%s", args[0], usage)
		return protocol.ExitInput
	}
}

type common struct {
	cfg         config.Config
	cfgErr      error
	compilerDir string
	timeout     time.Duration
	jsonOut     bool
	format      string
}

// loadConfig reads ./domainc.toml if present (flags take precedence).
func (a *App) loadConfig() (config.Config, error) {
	c, _, err := config.Load(config.FileName)
	return c, err
}

func (a *App) flags(name string, c *common) *flag.FlagSet {
	fs := flag.NewFlagSet(name, flag.ContinueOnError)
	fs.SetOutput(a.Stderr)
	cfg, err := a.loadConfig()
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		cfg = config.Default()
		c.cfgErr = err
	}
	c.cfg = cfg
	fs.StringVar(&c.compilerDir, "compiler-dir", cfg.CompilerDir, "Lean compiler directory (default: domainc.toml, $DOMAINC_COMPILER_DIR, ./compiler, then compiler/ beside the installed executable)")
	fs.DurationVar(&c.timeout, "timeout", 5*time.Minute, "worker timeout")
	fs.BoolVar(&c.jsonOut, "json", false, "print the raw worker response as JSON")
	fs.StringVar(&c.format, "format", "text", "output format for diagnostics: text | json | sarif (SARIF 2.1.0 for IDEs/code scanning)")
	return fs
}

var reqCounter atomic.Int64

func (a *App) call(ctx context.Context, c common, method string, params map[string]any) (*protocol.Response, int) {
	tc, err := a.Locate(c.compilerDir)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return nil, protocol.ExitToolchain
	}
	// #83: a project-side entry (domainc.toml [[domain]]) is compiled from the
	// project's sources and sent with the request, only with the explicit
	// opt-in; otherwise no project Lean code runs at all (ADR-0033).
	workDir := tc.CompilerDir
	if name, ok := params["entry"].(string); ok {
		if d, found := c.cfg.FindDomain(name); found {
			proj, code := a.prepareProject(ctx, c, tc, d, method)
			if proj == nil {
				return nil, code
			}
			params["project"] = proj
			// side effects of the project's Lean code (re-elaborated by
			// `verify`) stay in the project, never in the compiler directory
			workDir = proj["root"].(string)
		}
	}
	req := protocol.Request{Version: protocol.Version, ID: fmt.Sprintf("req-%d", reqCounter.Add(1)), Method: method, Params: params}
	res, err := runner.Run(ctx, runner.Config{WorkerPath: tc.WorkerPath, Dir: workDir, Timeout: c.timeout}, req)
	if res != nil && len(res.Stderr) > 0 {
		a.Stderr.Write(res.Stderr)
	}
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return nil, protocol.ExitToolchain
	}
	return res.Response, protocol.ExitCode(res.Response.Status)
}

func (a *App) report(r *protocol.Response, c common) {
	if c.format == "sarif" {
		b, err := sarif.Render(r, Version)
		if err != nil {
			fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
			return
		}
		fmt.Fprintln(a.Stdout, string(b))
		return
	}
	if c.jsonOut || c.format == "json" {
		b, _ := json.MarshalIndent(r, "", "  ")
		fmt.Fprintln(a.Stdout, string(b))
		return
	}
	for _, d := range r.Diagnostics {
		ob := ""
		if d.ObligationID != "" {
			ob = " [" + d.ObligationID + "]"
		}
		fmt.Fprintf(a.Stderr, "%s %s%s: %s\n", d.Severity, d.Code, ob, d.Message)
	}
	for _, o := range r.Obligations {
		fmt.Fprintf(a.Stdout, "obligation %-40s %s (%s)\n", o.ID, o.Status, o.Decl)
	}
	v := r.Verification
	fmt.Fprintf(a.Stdout, "verification: model=%s ir=%s backend=%s emission=%s\n", v.Model, v.IR, v.Backend, v.Emission)
	fmt.Fprintf(a.Stdout, "status: %s\n", r.Status)
}

func (a *App) version(ctx context.Context, args []string) int {
	var c common
	fs := a.flags("version", &c)
	if err := fs.Parse(args); err != nil {
		return protocol.ExitInput
	}
	fmt.Fprintf(a.Stdout, "domainc %s\nprotocol %d\n", Version, protocol.Version)
	r, code := a.call(ctx, c, "version", map[string]any{})
	if r == nil {
		fmt.Fprintln(a.Stdout, "compiler: unavailable")
		return code
	}
	var info struct {
		Compiler string `json:"compiler"`
		Lean     string `json:"lean"`
		Protocol int    `json:"protocol"`
	}
	if err := json.Unmarshal(r.Result, &info); err != nil {
		fmt.Fprintf(a.Stderr, "domainc: invalid version result: %v\n", err)
		return protocol.ExitToolchain
	}
	fmt.Fprintf(a.Stdout, "compiler %s\nlean %s\n", info.Compiler, info.Lean)
	return code
}

func (a *App) check(ctx context.Context, args []string, method string) int {
	var c common
	fs := a.flags(method, &c)
	entry := fs.String("entry", c.cfg.Entry, "registered entry point (e.g. Domain.Order; default from domainc.toml)")
	if err := fs.Parse(args); err != nil {
		return protocol.ExitInput
	}
	if *entry == "" || fs.NArg() != 0 {
		fmt.Fprintf(a.Stderr, "domainc %s: --entry is required and no positional arguments are accepted\n", method)
		return protocol.ExitInput
	}
	if c.cfgErr != nil {
		return protocol.ExitInput
	}
	r, code := a.call(ctx, c, method, map[string]any{"entry": *entry})
	if r != nil {
		a.report(r, c)
	}
	return code
}

// publishCmd runs generate or testgen: worker writes into a staging dir
// inside --out; the CLI inspects and publishes (ADR-0008).
func (a *App) publishCmd(ctx context.Context, args []string, method string) int {
	var c common
	fs := a.flags(method, &c)
	entry := fs.String("entry", c.cfg.Entry, "registered entry point (e.g. Domain.Order; default from domainc.toml)")
	target := fs.String("target", c.cfg.Target, "code generation target")
	defOut := c.cfg.OutputDir
	if method == "testgen" {
		defOut = "fixtures"
	}
	out := fs.String("out", defOut, "output directory (relative to the current directory)")
	graphErrors := fs.Bool("graph-errors", false, "include failing transitions in the Mermaid graph")
	backend := fs.String("backend", "default", "TypeScript backend: default | verified (pure IR logic; manifest backend=verified)")
	runtime := fs.Bool("runtime", false, "testgen: also write traces of the runtime model, to compare the layers of --arch clean with (ADR-0050)")
	arch := fs.String("arch", "", "layout of the output: clean (domain / application / adapters around a decider; targets typescript and python, ADR-0047)")
	timings := fs.Bool("timings", false, "print the duration of each phase (and each definition's translation validation) to stderr")
	timingsJSON := fs.String("timings-json", "", "also write the durations as JSON to this file")
	noCache := fs.Bool("no-cache", false, "validate the lowering again even when an identical earlier validation is cached (ADR-0043)")
	if err := fs.Parse(args); err != nil {
		return protocol.ExitInput
	}
	if *entry == "" || fs.NArg() != 0 {
		fmt.Fprintf(a.Stderr, "domainc %s: --entry is required and no positional arguments are accepted\n", method)
		return protocol.ExitInput
	}
	if c.cfgErr != nil {
		return protocol.ExitInput
	}
	if a.untrusted(c, *entry) {
		return protocol.ExitInput // before creating any output directory
	}
	cwd, err := os.Getwd()
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitInternal
	}
	outDir, err := project.ValidateOutDir(cwd, *out)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitInput
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitInternal
	}
	staging, err := os.MkdirTemp(outDir, ".domainc-staging-")
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitInternal
	}
	defer os.RemoveAll(staging)
	wantT := *timings || *timingsJSON != ""
	t0 := time.Now()
	params := map[string]any{
		"entry": *entry, "target": *target, "strict": true, "outDir": staging, "graphErrors": *graphErrors, "backend": *backend,
		"timings": wantT,
	}
	if method == "generate" && *arch != "" {
		params["arch"] = *arch
	}
	if method == "testgen" && *runtime {
		params["runtime"] = true
	}
	// #211: only the translation validation of the verified backend is cached
	var tvc *tvCacheSession
	if method == "generate" && *backend == "verified" && !*noCache {
		tvc = a.openTVCache(ctx, c, map[string]any{
			"method": method, "entry": *entry, "target": *target, "strict": true, "graphErrors": *graphErrors, "backend": *backend,
		})
		if tvc != nil {
			params["tvCache"] = a.tvCacheRequest(tvc)
			defer tvc.close()
		}
	}
	r, code := a.call(ctx, c, method, params)
	if r == nil {
		return code
	}
	if tvc != nil {
		if err := a.tvCacheFinish(ctx, tvc, r); err != nil {
			fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
			fmt.Fprintln(a.Stderr, "domainc: generation refused; existing outputs were left untouched")
			return protocol.ExitInput
		}
	}
	if wantT {
		if err := a.reportTimings(r.Timings, time.Since(t0), *timings, *timingsJSON); err != nil {
			fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
			return protocol.ExitInternal
		}
	}
	if code != protocol.ExitOK {
		a.report(r, c)
		fmt.Fprintln(a.Stderr, "domainc: generation refused; existing outputs were left untouched")
		return code
	}
	// Defence in depth: the worker must have passed the model gate.
	if r.Verification.Model != "verified" {
		fmt.Fprintln(a.Stderr, "domainc: worker reported ok without a verified model; refusing to publish")
		return protocol.ExitToolchain
	}
	arts, err := project.InspectStaging(staging, r.Artifacts, method == "generate" && *arch != "")
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitToolchain
	}
	tgt := *target
	if method == "testgen" {
		tgt = "fixtures"
	}
	archOut := ""
	if method == "generate" {
		archOut = *arch
	}
	m := project.Manifest{SchemaVersion: 1, Entry: *entry, Target: tgt, Arch: archOut, ProtocolVersion: protocol.Version,
		Verification: r.Verification, Obligations: r.Obligations, Artifacts: arts, Diagnostics: warningsOf(r.Diagnostics)}
	es, err := eventSchemasOf(r)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitToolchain
	}
	if err := project.CheckEventSchemas(outDir, es); err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitInput
	}
	m.EventSchemas = es

	if err := project.Publish(staging, outDir, m); err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		if errors.Is(err, project.ErrWouldOverwrite) || errors.Is(err, project.ErrPath) {
			return protocol.ExitInput
		}
		return protocol.ExitInternal
	}
	r.Artifacts = arts
	a.report(r, c)
	for _, x := range arts {
		fmt.Fprintf(a.Stdout, "wrote %s sha256=%s\n", filepath.Join(*out, x.Path), x.SHA256)
	}
	return protocol.ExitOK
}

func (a *App) explore(ctx context.Context, args []string) int {
	var c common
	fs := a.flags("explore", &c)
	entry := fs.String("entry", c.cfg.Entry, "registered entry point (default from domainc.toml)")
	maxStates := fs.Int("max-states", 10000, "upper bound on visited states")
	if err := fs.Parse(args); err != nil {
		return protocol.ExitInput
	}
	if *entry == "" || fs.NArg() != 0 || *maxStates < 1 {
		fmt.Fprintln(a.Stderr, "domainc explore: --entry is required and --max-states must be >= 1")
		return protocol.ExitInput
	}
	if c.cfgErr != nil {
		return protocol.ExitInput
	}
	r, code := a.call(ctx, c, "explore", map[string]any{"entry": *entry, "maxStates": *maxStates})
	if r == nil {
		return code
	}
	a.report(r, c)
	if !c.jsonOut && len(r.Result) > 0 && string(r.Result) != "null" {
		var res struct {
			Outcome        string   `json:"outcome"`
			Visited        []string `json:"visited"`
			Unreachable    []string `json:"unreachable"`
			Unvisited      []string `json:"unvisited"`
			Checker        string   `json:"checker"`
			Counterexample []struct {
				State, Command, Next string
			} `json:"counterexample"`
			ReplayedTo string `json:"replayedTo"`
		}
		if err := json.Unmarshal(r.Result, &res); err == nil {
			if res.Outcome == "complete" {
				fmt.Fprintf(a.Stdout, "exploration: %s (visited %d; unreachable %v)\n", res.Outcome, len(res.Visited), res.Unreachable)
			} else {
				fmt.Fprintf(a.Stdout, "exploration: %s (visited %d; not visited %v — nothing is claimed about them)\n", res.Outcome, len(res.Visited), res.Unvisited)
			}
			if res.Checker == "" {
				fmt.Fprintln(a.Stdout, "note: no invariant checker is registered for this entry; only reachability was explored")
			}
			for i, s := range res.Counterexample {
				fmt.Fprintf(a.Stdout, "  %d. %s --%s--> %s\n", i+1, s.State, s.Command, s.Next)
			}
		}
	}
	return code
}

// initCmd writes domainc.toml in the current directory (never overwrites).
func (a *App) initCmd(args []string) int {
	fs := flag.NewFlagSet("init", flag.ContinueOnError)
	fs.SetOutput(a.Stderr)
	entry := fs.String("entry", "Domain.Order", "registered entry point")
	dir := fs.String("compiler-dir", "", "Lean compiler directory to pin in domainc.toml (default: none; found at run time, ADR-0039)")
	if err := fs.Parse(args); err != nil || fs.NArg() != 0 {
		return protocol.ExitInput
	}
	f, err := os.OpenFile(config.FileName, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o644)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc init: %v (an existing domainc.toml is never overwritten)\n", err)
		return protocol.ExitInput
	}
	defer f.Close()
	if _, err := f.WriteString(config.Template(*entry, *dir)); err != nil {
		fmt.Fprintf(a.Stderr, "domainc init: %v\n", err)
		return protocol.ExitInternal
	}
	fmt.Fprintf(a.Stdout, "wrote %s\n", config.FileName)
	fmt.Fprintln(a.Stdout, "next: run `domainc doctor` (it shows which compiler directory is used), then `domainc check`.")
	fmt.Fprintln(a.Stdout, "note: register domains in domainc.toml ([[domain]] with [trust] run_project_lean = true; see the commented template).")
	return protocol.ExitOK
}

// doctor checks the environment without changing it (no installs).
func (a *App) doctor(ctx context.Context, args []string) int {
	var c common
	fs := a.flags("doctor", &c)
	if err := fs.Parse(args); err != nil || fs.NArg() != 0 {
		return protocol.ExitInput
	}
	failed := false
	check := func(name string, ok bool, detail string) {
		mark := "ok  "
		if !ok {
			mark = "FAIL"
			failed = true
		}
		fmt.Fprintf(a.Stdout, "%s %-22s %s\n", mark, name, detail)
	}
	if c.cfgErr != nil {
		check("domainc.toml", false, c.cfgErr.Error())
	} else if _, found, _ := config.Load(config.FileName); found {
		check("domainc.toml", true, "parsed")
	} else {
		check("domainc.toml", true, "absent (defaults)")
	}
	tc, err := a.Locate(c.compilerDir)
	if err != nil {
		check("compiler/worker", false, err.Error())
		return protocol.ExitToolchain
	}
	pinVer := tc.LeanPin[strings.LastIndex(tc.LeanPin, ":")+1:]
	pinVer = strings.TrimPrefix(pinVer, "v")
	check("toolchain pin", pinVer != "", tc.LeanPin)
	if pinVer == "" {
		return protocol.ExitToolchain
	}
	leanOut, lerr := runTool(ctx, tc.CompilerDir, "lean", "--version")
	leanOK, leanShown := leanStatus(leanOut, lerr, pinVer)
	check("lean (pinned via elan)", leanOK, leanShown)
	lakeOut, kerr := runTool(ctx, tc.CompilerDir, "lake", "--version")
	lakeOK, lakeShown := lakeStatus(lakeOut, kerr)
	check("lake", lakeOK, lakeShown)
	check("worker binary", true, "present: "+tc.WorkerPath+" (freshness is checked per entry by check/generate)")
	r, code := a.call(ctx, c, "version", map[string]any{})
	if r == nil {
		check("worker protocol", false, fmt.Sprintf("worker did not answer (exit %d)", code))
	} else {
		var info struct {
			Protocol int    `json:"protocol"`
			Compiler string `json:"compiler"`
			Lean     string `json:"lean"`
		}
		_ = json.Unmarshal(r.Result, &info)
		check("worker protocol", info.Protocol == protocol.Version, fmt.Sprintf("v%d (CLI v%d), compiler %s", info.Protocol, protocol.Version, info.Compiler))
		check("worker lean version", strings.HasPrefix(info.Lean, pinVer), info.Lean+" (pin "+pinVer+")")
	}
	if failed {
		return protocol.ExitToolchain
	}
	return protocol.ExitOK
}

func runTool(ctx context.Context, dir string, name string, args ...string) (string, error) {
	cmd := exec.CommandContext(ctx, name, args...) // no shell
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	return string(out), err
}

// #322: elan prints its own lines (`info: downloading ...`) before the
// tool's when it fetches the toolchain on first use, so doctor shows the
// line with the version, else the first line as before. What is shown does
// not change whether the check passes.
func leanStatus(out string, err error, pinVer string) (bool, string) {
	return err == nil && strings.Contains(out, "version "+pinVer), lineWith(out, err, "version "+pinVer)
}

func lakeStatus(out string, err error) (bool, string) {
	return err == nil, lineWith(out, err, "Lake version")
}

// lineWith is the first line of s containing want, else firstLine(s, err).
func lineWith(s string, err error, want string) string {
	if err == nil {
		for _, l := range strings.Split(s, "\n") {
			if strings.Contains(l, want) {
				return strings.TrimSpace(l)
			}
		}
	}
	return firstLine(s, err)
}

func firstLine(s string, err error) string {
	if err != nil {
		return err.Error()
	}
	return strings.TrimSpace(strings.SplitN(s, "\n", 2)[0])
}

// eventSchemasOf extracts the event schema versions reported by the worker.
// A malformed report is an error (never silently ignored).
func eventSchemasOf(r *protocol.Response) ([]project.EventSchema, error) {
	if len(r.Result) == 0 || string(r.Result) == "null" {
		return nil, nil
	}
	var res struct {
		EventSchemas []struct {
			Version int             `json:"version"`
			Type    string          `json:"type"`
			IR      json.RawMessage `json:"ir"`
		} `json:"eventSchemas"`
	}
	if err := json.Unmarshal(r.Result, &res); err != nil {
		return nil, fmt.Errorf("malformed event schema report: %w", err)
	}
	out := []project.EventSchema{}
	for i, v := range res.EventSchemas {
		if v.Version != i+1 || len(v.IR) == 0 {
			return nil, fmt.Errorf("malformed event schema report (version %d)", v.Version)
		}
		h := sha256.Sum256(v.IR)
		out = append(out, project.EventSchema{Version: v.Version, Type: v.Type, SHA256: hex.EncodeToString(h[:])})
	}
	if len(out) == 0 {
		return nil, nil
	}
	return out, nil
}
func (a *App) graph(ctx context.Context, args []string) int {
	var c common
	fs := a.flags("graph", &c)
	entry := fs.String("entry", c.cfg.Entry, "registered entry point")
	abstract := fs.Bool("abstract", false, "abstract graph of observed transitions (data deciders)")
	depth := fs.Int("depth", 2, "--abstract: rounds of exploring states reached by accepted commands (0-8)")
	maxStates := fs.Int("max-states", 256, "--abstract: at most this many explored states (1-4096)")
	if err := fs.Parse(args); err != nil || fs.NArg() != 0 || *entry == "" || c.cfgErr != nil {
		return protocol.ExitInput
	}
	// #135: bounded so a graph stays a quick, observational tool
	if *depth < 0 || *depth > 8 || *maxStates < 1 || *maxStates > 4096 {
		fmt.Fprintln(a.Stderr, "domainc graph: --depth must be 0-8 and --max-states 1-4096")
		return protocol.ExitInput
	}
	r, code := a.call(ctx, c, "graph", map[string]any{"entry": *entry, "abstract": *abstract, "depth": *depth, "maxStates": *maxStates})
	if r == nil {
		return code
	}
	for _, d := range r.Diagnostics {
		fmt.Fprintf(a.Stderr, "%s %s: %s\n", d.Severity, d.Code, d.Message)
	}
	var res struct {
		Mermaid string `json:"mermaid"`
	}
	if code == protocol.ExitOK && json.Unmarshal(r.Result, &res) == nil {
		fmt.Fprint(a.Stdout, res.Mermaid)
	}
	return code
}

// warningsOf keeps the warnings for the manifest (#175): information-level
// diagnostics stay in the command output only, so manifests without
// warnings are unchanged.
func warningsOf(ds []protocol.Diagnostic) []protocol.Diagnostic {
	var w []protocol.Diagnostic
	for _, d := range ds {
		if d.Severity == "warning" {
			w = append(w, d)
		}
	}
	return w
}

// reportTimings prints the worker's phase durations as a table (stderr) and
// writes them as JSON (#184). "cli total" includes building the project's
// Lean files and starting the worker; the worker's own phases follow.
func (a *App) reportTimings(ts []protocol.Timing, total time.Duration, table bool, jsonPath string) error {
	all := append([]protocol.Timing{{Name: "cli total (project build, worker)", Ms: total.Milliseconds()}}, ts...)
	if table {
		fmt.Fprintln(a.Stderr, "timings (ms):")
		for _, t := range all {
			fmt.Fprintf(a.Stderr, "  %8d  %s\n", t.Ms, t.Name)
		}
	}
	if jsonPath != "" {
		b, err := json.MarshalIndent(map[string]any{"timings": all}, "", "  ")
		if err != nil {
			return err
		}
		if err := os.WriteFile(jsonPath, append(b, '\n'), 0o644); err != nil {
			return err
		}
	}
	return nil
}
