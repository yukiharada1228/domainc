//go:build e2e

package e2e

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// ADR-0062: generate --arch clean warns when a data decider entry declares no
// event_schemas (the layers then store events without their schema: no
// upcasts, no fingerprints). Not an error; not given for other outputs, nor
// when the schemas are declared.
func TestEventSchemasWarning(t *testing.T) {
	root := repoRoot(t)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	shapes := filepath.Join(root, "tests", "e2e", "testdata", "cleanarch-shapes")
	cfg, err := os.ReadFile(filepath.Join(shapes, "domainc.toml"))
	if err != nil {
		t.Fatal(err)
	}
	const declared = "event_schemas = [\"Toggle.Event\"]\n"
	if !strings.Contains(string(cfg), declared) {
		t.Fatalf("the Toggle entry of cleanarch-shapes no longer declares %q", declared)
	}
	warned := func(name, toml string, args ...string) bool {
		ws := filepath.Join(t.TempDir(), name)
		os.MkdirAll(ws, 0o755)
		if err := exec.Command("cp", "-R", filepath.Join(shapes, "spec"), ws).Run(); err != nil {
			t.Fatal(err)
		}
		os.WriteFile(filepath.Join(ws, "domainc.toml"), []byte(toml), 0o644)
		t.Chdir(ws)
		if code, msg := runCLIHere(t, append([]string{"generate", "--entry", "Toggle", "--out", "out"}, args...)...); code != 0 {
			t.Fatalf("%s: generate: %d\n%s", name, code, msg)
		}
		raw, _ := os.ReadFile(filepath.Join(ws, "out", "domainc-manifest.json"))
		var m struct {
			Diagnostics []struct {
				Code     string `json:"code"`
				Severity string `json:"severity"`
				Message  string `json:"message"`
			} `json:"diagnostics"`
		}
		if err := json.Unmarshal(raw, &m); err != nil {
			t.Fatalf("%s: manifest: %v", name, err)
		}
		for _, d := range m.Diagnostics {
			if d.Code == "W_EVENT_SCHEMAS_MISSING" {
				if d.Severity != "warning" {
					t.Errorf("%s: W_EVENT_SCHEMAS_MISSING has severity %q", name, d.Severity)
				}
				// ADR-0065: it says when to declare them
				if !strings.Contains(d.Message, "before the event type changes") || !strings.Contains(d.Message, "schema 1") {
					t.Errorf("%s: W_EVENT_SCHEMAS_MISSING does not say to declare the schemas before the event type changes: %s", name, d.Message)
				}
				return true
			}
		}
		return false
	}
	without := strings.Replace(string(cfg), declared, "", 1)
	for _, c := range []struct {
		name, toml string
		args       []string
		want       bool
	}{
		{"clean, declared", string(cfg), []string{"--arch", "clean"}, false},
		{"clean, not declared", without, []string{"--arch", "clean"}, true},
		{"clean python, not declared", without, []string{"--arch", "clean", "--target", "python"}, true},
		{"single module, not declared", without, nil, false},
	} {
		if got := warned(strings.ReplaceAll(c.name, " ", ""), c.toml, c.args...); got != c.want {
			t.Errorf("%s: W_EVENT_SCHEMAS_MISSING given=%v, want %v", c.name, got, c.want)
		}
	}
}
