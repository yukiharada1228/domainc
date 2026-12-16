// Package cli implements the domainc command line. It transports requests
// to the Lean worker and publishes results; it holds no business semantics
// and never decides verification status itself.
package cli

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sync/atomic"
	"time"

	"github.com/yukiharada1228/domainc/internal/project"
	"github.com/yukiharada1228/domainc/internal/protocol"
	"github.com/yukiharada1228/domainc/internal/runner"
	"github.com/yukiharada1228/domainc/internal/toolchain"
)

// Version of the Go CLI.
const Version = "0.1.0"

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
  check    --entry NAME         type/proof check a registered entry (compiled)
  verify   --entry NAME         re-elaborate the entry's source; report failed
                                obligations with their unsolved goals
  explore  --entry NAME [--max-states N]
                                bounded reachability from the initial state; shortest
                                counterexample for the entry's invariant checker
                                (exit 5 when the bound is reached: inconclusive)
  testgen  --entry NAME [--out fixtures]
                                fixtures (decimal-string bigints) with expected results
                                from the Lean reference semantics
  generate --entry NAME --target typescript --out DIR
                                generate code after the verification gate
`

func (a *App) Run(ctx context.Context, args []string) int {
	if len(args) == 0 {
		fmt.Fprint(a.Stderr, usage)
		return protocol.ExitInput
	}
	switch args[0] {
	case "version":
		return a.version(ctx, args[1:])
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
	case "-h", "--help", "help":
		fmt.Fprint(a.Stdout, usage)
		return protocol.ExitOK
	default:
		fmt.Fprintf(a.Stderr, "domainc: unknown command %q\n%s", args[0], usage)
		return protocol.ExitInput
	}
}

type common struct {
	compilerDir string
	timeout     time.Duration
	jsonOut     bool
}

func (a *App) flags(name string, c *common) *flag.FlagSet {
	fs := flag.NewFlagSet(name, flag.ContinueOnError)
	fs.SetOutput(a.Stderr)
	fs.StringVar(&c.compilerDir, "compiler-dir", "", "Lean compiler directory (default $DOMAINC_COMPILER_DIR or ./compiler)")
	fs.DurationVar(&c.timeout, "timeout", 5*time.Minute, "worker timeout")
	fs.BoolVar(&c.jsonOut, "json", false, "print the raw worker response as JSON")
	return fs
}

var reqCounter atomic.Int64

func (a *App) call(ctx context.Context, c common, method string, params map[string]any) (*protocol.Response, int) {
	tc, err := a.Locate(c.compilerDir)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return nil, protocol.ExitToolchain
	}
	req := protocol.Request{Version: protocol.Version, ID: fmt.Sprintf("req-%d", reqCounter.Add(1)), Method: method, Params: params}
	res, err := runner.Run(ctx, runner.Config{WorkerPath: tc.WorkerPath, Dir: tc.CompilerDir, Timeout: c.timeout}, req)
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
	if c.jsonOut {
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
	entry := fs.String("entry", "", "registered entry point (e.g. Domain.Order)")
	if err := fs.Parse(args); err != nil {
		return protocol.ExitInput
	}
	if *entry == "" || fs.NArg() != 0 {
		fmt.Fprintf(a.Stderr, "domainc %s: --entry is required and no positional arguments are accepted\n", method)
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
	entry := fs.String("entry", "", "registered entry point (e.g. Domain.Order)")
	target := fs.String("target", "typescript", "code generation target")
	defOut := "generated"
	if method == "testgen" {
		defOut = "fixtures"
	}
	out := fs.String("out", defOut, "output directory (relative to the current directory)")
	graphErrors := fs.Bool("graph-errors", false, "include failing transitions in the Mermaid graph")
	if err := fs.Parse(args); err != nil {
		return protocol.ExitInput
	}
	if *entry == "" || fs.NArg() != 0 {
		fmt.Fprintf(a.Stderr, "domainc %s: --entry is required and no positional arguments are accepted\n", method)
		return protocol.ExitInput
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
	r, code := a.call(ctx, c, method, map[string]any{
		"entry": *entry, "target": *target, "strict": true, "outDir": staging, "graphErrors": *graphErrors,
	})
	if r == nil {
		return code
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
	arts, err := project.InspectStaging(staging, r.Artifacts)
	if err != nil {
		fmt.Fprintf(a.Stderr, "domainc: %v\n", err)
		return protocol.ExitToolchain
	}
	tgt := *target
	if method == "testgen" {
		tgt = "fixtures"
	}
	m := project.Manifest{SchemaVersion: 1, Entry: *entry, Target: tgt, ProtocolVersion: protocol.Version,
		Verification: r.Verification, Obligations: r.Obligations, Artifacts: arts}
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
	entry := fs.String("entry", "", "registered entry point")
	maxStates := fs.Int("max-states", 10000, "upper bound on visited states")
	if err := fs.Parse(args); err != nil {
		return protocol.ExitInput
	}
	if *entry == "" || fs.NArg() != 0 || *maxStates < 1 {
		fmt.Fprintln(a.Stderr, "domainc explore: --entry is required and --max-states must be >= 1")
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
			Counterexample []struct {
				State, Command, Next string
			} `json:"counterexample"`
			ReplayedTo string `json:"replayedTo"`
		}
		if err := json.Unmarshal(r.Result, &res); err == nil {
			fmt.Fprintf(a.Stdout, "exploration: %s (visited %d; unreachable %v)\n", res.Outcome, len(res.Visited), res.Unreachable)
			for i, s := range res.Counterexample {
				fmt.Fprintf(a.Stdout, "  %d. %s --%s--> %s\n", i+1, s.State, s.Command, s.Next)
			}
		}
	}
	return code
}
