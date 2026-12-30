//go:build e2e

package e2e

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// ADR-0057: the TypeScript layout and the Python layout store the same
// tables and the same values, so one database file can be used by both. A
// scenario is run in two parts on one file: the first part by one language,
// the second by the other (which sends the commands of the first part again
// with their ids, executes the rest, asks the queries, rebuilds every read
// model and asks the queries again). Everything printed - the view models,
// the stores, the rows of the tables with their values parsed - must be what
// a run in one language only prints.
//
// (The name keeps this test, in the order by name that scripts/e2e-sharded.sh
// deals the tests out in, after the heavy ones: TestRuntimeConformance and
// TestSqliteAdapters stay in different processes.)
func TestTwoLanguagesOneSqliteFile(t *testing.T) {
	root := repoRoot(t)
	data := filepath.Join(root, "tests", "e2e", "testdata", "cleanarch")
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	shapes := filepath.Join("tests", "e2e", "testdata", "cleanarch-shapes")
	diff := filepath.Join(root, "tests", "differential")
	for _, d := range []struct {
		name    string
		entry   []string
		project string
		models  int
		split   int // the step the second part starts at (commands are accepted on both sides of it)
	}{
		{"subscription", []string{"--entry", "Domain.Subscription"}, "", 1, 25},
		{"tricky", []string{"--entry", "Tricky"}, shapes, 2, 12},
		{"meter", []string{"--entry", "Meter"}, shapes, 1, 2},
		{"toggle", []string{"--entry", "Toggle"}, shapes, 0, 4},
	} {
		ws := t.TempDir()
		if d.project != "" {
			for _, f := range []string{"spec", "domainc.toml"} {
				if err := exec.Command("cp", "-R", filepath.Join(root, d.project, f), ws).Run(); err != nil {
					t.Fatal(err)
				}
			}
		}
		t.Chdir(ws)
		t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
		pkg := d.name + "_py"
		for _, c := range [][]string{
			append([]string{"testgen", "--runtime", "--out", "fixtures"}, d.entry...),
			append([]string{"generate", "--arch", "clean", "--out", "ts/gen"}, d.entry...),
			append([]string{"generate", "--arch", "clean", "--target", "python", "--out", pkg}, d.entry...),
		} {
			if code, msg := runCLIHere(t, c...); code != 0 {
				t.Fatalf("%s %v: %d\n%s", d.name, c, code, msg)
			}
		}
		fixtures := filepath.Join(ws, "fixtures", d.name+".runtime.fixtures.json")
		scenario := filepath.Join(data, d.name+".scenario.json")
		os.Remove(filepath.Join(ws, "ts", "gen", "domainc-manifest.json"))
		cfg, _ := os.ReadFile(filepath.Join(data, "tsconfig.json"))
		os.WriteFile(filepath.Join(ws, "ts", "tsconfig.json"), cfg, 0o644)
		run(t, filepath.Join(ws, "ts"), tsc, "-p", filepath.Join(ws, "ts", "tsconfig.json"))
		var all []map[string]json.RawMessage
		sb, _ := os.ReadFile(scenario)
		if err := json.Unmarshal(sb, &all); err != nil || len(all) <= d.split {
			t.Fatalf("%s: scenario: %v (%d steps)", d.name, err, len(all))
		}
		// the harnesses leave out steps that are not requests (ADR-0067: {"sagaChanges": true})
		var steps []map[string]json.RawMessage
		for _, st := range all {
			if _, ok := st["useCase"]; ok {
				steps = append(steps, st)
			}
		}
		n, half := itoa(len(steps)), itoa(d.split)
		// one part of the scenario, by one language, on one file
		part := func(lang, db, from, to, second string) string {
			var cmd *exec.Cmd
			if lang == "typescript" {
				cmd = exec.Command("node", filepath.Join(diff, "sqlite_cross.mjs"), filepath.Join(ws, "ts", "dist"), fixtures, scenario, db, from, to, second, second)
			} else {
				cmd = exec.Command("python3", "-I", filepath.Join(diff, "sqlite_cross.py"), ws, pkg, fixtures, scenario, db, from, to, second, second)
			}
			var stderr bytes.Buffer
			cmd.Stderr = &stderr
			out, err := cmd.Output()
			if err != nil {
				t.Fatalf("%s %s on %s [%s, %s): %v\n%s", d.name, lang, filepath.Base(db), from, to, err, stderr.String())
			}
			return string(out)
		}
		// first part by `a`, second part by `b`
		both := func(a, b string) [2]string {
			db := filepath.Join(t.TempDir(), "app.db")
			return [2]string{part(a, db, "0", half, "0"), part(b, db, half, n, "1")}
		}
		ts := both("typescript", "typescript")
		py := both("python", "python")
		// the run in one language is a run worth comparing with: commands were
		// accepted in both parts, commands sent again were answered as
		// duplicates, the read models were rebuilt, the rows were printed
		for _, want := range []string{`"status":"accepted"`, `"status":"duplicate"`, `"rows":`} {
			if !strings.Contains(ts[1], want) {
				t.Errorf("%s: the second part prints no %s", d.name, want)
			}
		}
		if !strings.Contains(ts[0], `"status":"accepted"`) {
			t.Errorf("%s: the first part accepts no command", d.name)
		}
		if d.models > 0 && (!strings.Contains(ts[1], `"rebuildAll":{"aggregates":`) || !strings.Contains(ts[1], `"current":true`) ||
			!strings.Contains(ts[1], `"when":"after the rebuild"`) || !strings.Contains(ts[1], `"generation":1`)) {
			t.Errorf("%s: the second part did not rebuild the read models or ask the queries afterwards", d.name)
		}
		for name, got := range map[string][2]string{
			"python only":            py,
			"typescript then python": both("typescript", "python"),
			"python then typescript": both("python", "typescript"),
		} {
			for i, what := range []string{"first", "second"} {
				if got[i] != ts[i] {
					t.Errorf("%s, %s: the %s part differs from the run in TypeScript only:\n%s", d.name, name, what, firstDifference(ts[i], got[i]))
				}
			}
		}
	}
}

func itoa(n int) string {
	b, _ := json.Marshal(n)
	return string(b)
}

// The first line two outputs differ in.
func firstDifference(want, got string) string {
	w, g := strings.Split(want, "\n"), strings.Split(got, "\n")
	for i := 0; i < len(w) || i < len(g); i++ {
		var a, b string
		if i < len(w) {
			a = w[i]
		}
		if i < len(g) {
			b = g[i]
		}
		if a != b {
			if len(a) > 600 {
				a = a[:600]
			}
			if len(b) > 600 {
				b = b[:600]
			}
			return "line " + itoa(i+1) + "\n  typescript only: " + a + "\n  this run:        " + b
		}
	}
	return "(no difference)"
}
