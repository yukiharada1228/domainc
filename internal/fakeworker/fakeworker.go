// Package fakeworker provides a scripted stand-in for the Lean worker, used
// by Go tests. A test binary re-executes itself with FAKE_WORKER_MODE set.
package fakeworker

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"time"
)

const EnvMode = "FAKE_WORKER_MODE"

func okResp(id string, extra map[string]any) map[string]any {
	r := map[string]any{
		"version": 1, "id": id, "status": "ok", "diagnostics": []any{},
		"verification": map[string]any{"model": "verified", "ir": "not_verified", "backend": "not_verified", "emission": "not_verified"},
		"obligations":  []any{map[string]any{"id": "o", "status": "proved", "decl": "d", "statement": "s", "axioms": []any{}}},
		"artifacts":    []any{}, "result": nil,
	}
	for k, v := range extra {
		r[k] = v
	}
	return r
}

// MaybeRun acts as the worker and exits if FAKE_WORKER_MODE is set.
func MaybeRun() {
	mode := os.Getenv(EnvMode)
	if mode == "" {
		return
	}
	in, _ := io.ReadAll(os.Stdin)
	var req struct {
		ID     string         `json:"id"`
		Method string         `json:"method"`
		Params map[string]any `json:"params"`
	}
	_ = json.Unmarshal(in, &req)
	out := func(v any) {
		b, _ := json.Marshal(v)
		fmt.Println(string(b))
	}
	switch mode {
	case "ok":
		r := okResp(req.ID, nil)
		if req.Method == "version" {
			r["result"] = map[string]any{"protocol": 1, "compiler": "fake", "lean": "fake"}
		}
		if req.Method == "generate" {
			dir, _ := req.Params["outDir"].(string)
			_ = os.WriteFile(filepath.Join(dir, "order.ts"), []byte("export {};\n"), 0o644)
			r["artifacts"] = []any{map[string]any{"path": "order.ts"}}
		}
		out(r)
	case "proof_failed":
		r := okResp(req.ID, map[string]any{"status": "proof_failed",
			"diagnostics": []any{map[string]any{"code": "E_PROOF_AXIOM", "severity": "error", "message": "sorryAx", "obligationId": "x"}}})
		r["verification"] = map[string]any{"model": "not_verified", "ir": "not_verified", "backend": "not_verified", "emission": "not_verified"}
		r["obligations"] = []any{}
		out(r)
	case "ok_warning": // #175: generate with a warning and an info diagnostic
		dir, _ := req.Params["outDir"].(string)
		_ = os.WriteFile(filepath.Join(dir, "order.ts"), []byte("export {};\n"), 0o644)
		out(okResp(req.ID, map[string]any{
			"artifacts": []any{map[string]any{"path": "order.ts"}},
			"diagnostics": []any{
				map[string]any{"code": "W_IR_NOT_VALIDATED", "severity": "warning", "message": "translation validation of the lowering failed; ir stays not_verified: [failed for Domain.X.evolve]"},
				map[string]any{"code": "I_TRIVIAL_INVARIANT", "severity": "info", "message": "the model invariant is `True`"},
			}}))
	case "ok_unverified": // lies: ok but model not verified
		r := okResp(req.ID, nil)
		r["verification"] = map[string]any{"model": "not_verified", "ir": "not_verified", "backend": "not_verified", "emission": "not_verified"}
		out(r)
	case "extra_stdout":
		fmt.Println("hello")
		out(okResp(req.ID, nil))
	case "bad_json":
		fmt.Println("{not json")
	case "wrong_id":
		out(okResp("other", nil))
	case "unknown_field":
		out(okResp(req.ID, map[string]any{"surprise": true}))
	case "sleep":
		time.Sleep(10 * time.Second)
	case "big":
		fmt.Println(strings.Repeat("x", 1<<20))
	case "crash":
		fmt.Fprintln(os.Stderr, "boom")
		os.Exit(3)
	case "escape": // claims an artifact outside the output dir
		r := okResp(req.ID, map[string]any{"artifacts": []any{map[string]any{"path": "../evil.ts"}}})
		out(r)
	case "subdir": // nested artifact path
		dir, _ := req.Params["outDir"].(string)
		_ = os.MkdirAll(filepath.Join(dir, "sub"), 0o755)
		_ = os.WriteFile(filepath.Join(dir, "sub", "x.ts"), []byte("x"), 0o644)
		out(okResp(req.ID, map[string]any{"artifacts": []any{map[string]any{"path": "sub/x.ts"}}}))
	case "layout": // ADR-0046: nested artifacts; the use cases come from FAKE_WORKER_USECASES
		dir, _ := req.Params["outDir"].(string)
		arts := []any{}
		names := []string{"domain/order.ts", "main.ts"}
		for _, u := range strings.Fields(os.Getenv("FAKE_WORKER_USECASES")) {
			names = append(names, "application/usecases/"+u+".ts")
		}
		for _, n := range names {
			p := filepath.Join(dir, filepath.FromSlash(n))
			_ = os.MkdirAll(filepath.Dir(p), 0o755)
			_ = os.WriteFile(p, []byte("// "+n+" arch="+fmt.Sprint(req.Params["arch"])+"\n"), 0o644)
			arts = append(arts, map[string]any{"path": n})
		}
		out(okResp(req.ID, map[string]any{"artifacts": arts}))
	case "verified_but_rejected": // inconsistent: verified with a rejected obligation
		r := okResp(req.ID, nil)
		r["obligations"] = []any{map[string]any{"id": "o", "status": "rejected", "decl": "d", "statement": "s", "axioms": []any{"sorryAx"}}}
		out(r)
	case "extra_file": // writes a file it does not report
		dir, _ := req.Params["outDir"].(string)
		_ = os.WriteFile(filepath.Join(dir, "order.ts"), []byte("x"), 0o644)
		_ = os.WriteFile(filepath.Join(dir, "sneaky.ts"), []byte("x"), 0o644)
		out(okResp(req.ID, map[string]any{"artifacts": []any{map[string]any{"path": "order.ts"}}}))
	case "symlink":
		dir, _ := req.Params["outDir"].(string)
		_ = os.Symlink("/etc/passwd", filepath.Join(dir, "order.ts"))
		out(okResp(req.ID, map[string]any{"artifacts": []any{map[string]any{"path": "order.ts"}}}))
	default:
		fmt.Fprintln(os.Stderr, "unknown fake mode", mode)
		os.Exit(99)
	}
	os.Exit(0)
}
