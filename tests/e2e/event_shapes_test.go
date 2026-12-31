//go:build e2e

package e2e

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

// ADR-0062: stored events read by a layer whose event type has changed. A
// small account spec (deposited (amount) | withdrew (amount) | closed) is
// changed in the ways of the ADR's investigation; a layer is generated from
// the first version and from each changed one, in TypeScript and Python. The
// first version writes a SQLite file, the changed one reads it.
//
// Events written now carry the version of their stored shape and name their
// constructors and fields, so a changed layer never reads an old event as
// another one: every aggregate is read either as it was written or not at all
// (the read fails). Before ADR-0062 constructors were stored by position, and
// reordering, inserting or splitting constructors read old events silently as
// other constructors. Rows written that way (version 1, without a version)
// are still read, and appended to; a changed layer of a domain that declares
// no event schemas still reads them by position (known: they do not say
// which schema they were written in; a layer declaring the schemas reads
// them in the schema recorded for them: ADR-0065, TestStoredEventSchemas).
func TestStoredEventShapeChanges(t *testing.T) {
	var names []string
	for name := range eventShapeVariants {
		if name != "v1_schemas" && name != "advice_renamed" && name != "advice_declared" && name != "changed_schemas" {
			names = append(names, name)
		}
	}
	storedEventShapes(t, names, false)
}

// ADR-0062: a layer of a domain declaring its event schemas (event_schemas)
// stores events in version 3, with the schema they were written in; a layer
// of a later schema reads them through the upcast of the spec (ADR-0028),
// also where a constructor was renamed. A layer that does not know the
// schemas, or knows only earlier ones, refuses them. (A test of its own so
// that neither test is heavy: ADR-0060.)
func TestStoredEventSchemas(t *testing.T) {
	storedEventShapes(t, []string{"v1", "v1_schemas", "advice", "advice_renamed", "advice_declared", "changed_schemas"}, true)
}

// storedEventShapes generates the layers of the variants named (v1 among
// them), and checks how each reads what v1 wrote; then the rows of version 1
// or, with schemas, the event schemas (version 3).
func storedEventShapes(t *testing.T, names []string, schemas bool) {
	root := repoRoot(t)
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	diff := filepath.Join(root, "tests", "differential")
	ws := t.TempDir()
	t.Chdir(ws)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	for _, name := range names {
		v := eventShapeVariants[name]
		dir := filepath.Join(ws, name)
		if err := os.MkdirAll(filepath.Join(dir, "spec"), 0o755); err != nil {
			t.Fatal(err)
		}
		os.WriteFile(filepath.Join(dir, "spec", "Acct.lean"), []byte(v.spec()), 0o644)
		os.WriteFile(filepath.Join(dir, "domainc.toml"), []byte(strings.Replace(eventShapeToml, `"Acct.balanceOf"]`, `"Acct.balanceOf"`+v.ir+`]`, 1)+v.toml), 0o644)
		t.Chdir(dir)
		for _, c := range [][]string{
			{"generate", "--arch", "clean", "--out", "ts"},
			{"generate", "--arch", "clean", "--target", "python", "--out", "acct_py"},
		} {
			if code, msg := runCLIHere(t, c...); code != 0 {
				t.Fatalf("%s %v: %d\n%s", name, c, code, msg)
			}
		}
		os.Remove(filepath.Join(dir, "ts", "domainc-manifest.json"))
		// ADR-0062: the fingerprints the layers embed are the manifest's
		if schemas && strings.Contains(v.toml, "event_schemas") {
			var mf struct {
				EventSchemas []struct {
					Version int    `json:"version"`
					SHA256  string `json:"sha256"`
				} `json:"eventSchemas"`
			}
			raw, _ := os.ReadFile(filepath.Join(dir, "acct_py", "domainc-manifest.json"))
			if err := json.Unmarshal(raw, &mf); err != nil || len(mf.EventSchemas) == 0 {
				t.Fatalf("%s: no event schemas in the manifest: %v\n%s", name, err, raw)
			}
			ts, _ := os.ReadFile(filepath.Join(dir, "ts", "main.ts"))
			py, _ := os.ReadFile(filepath.Join(dir, "acct_py", "main.py"))
			k := strings.Count(string(ts), "sha256: \"")
			if k == 0 || k > len(mf.EventSchemas) || strings.Count(string(py), "EventSchemaFingerprint(") != k {
				t.Errorf("%s: %d fingerprints in main.ts; the manifest has %d versions", name, k, len(mf.EventSchemas))
			}
			for _, e := range mf.EventSchemas[:k] {
				if !strings.Contains(string(ts), fmt.Sprintf("{ version: %d, type: ", e.Version)) || !strings.Contains(string(ts), fmt.Sprintf("sha256: %q", e.SHA256)) ||
					!strings.Contains(string(py), fmt.Sprintf("EventSchemaFingerprint(%d, ", e.Version)) || !strings.Contains(string(py), fmt.Sprintf("%q),", e.SHA256)) {
					t.Errorf("%s: the fingerprint of version %d in the manifest (%s) is not the one the layers embed", name, e.Version, e.SHA256)
				}
			}
		}
	}
	t.Chdir(ws)
	// ADR-0065: a declared schema that is not one of the event schemas is
	// refused before anything is generated
	if schemas {
		dir := filepath.Join(ws, "advice_declared")
		toml, _ := os.ReadFile(filepath.Join(dir, "domainc.toml"))
		bad := strings.Replace(string(toml), "legacy_event_schema = 1", "legacy_event_schema = 3", 1)
		if bad == string(toml) {
			t.Fatal("advice_declared does not declare legacy_event_schema = 1")
		}
		os.WriteFile(filepath.Join(dir, "domainc.toml"), []byte(bad), 0o644)
		t.Chdir(dir)
		if code, msg := runCLIHere(t, "generate", "--arch", "clean", "--out", "bad"); code == 0 || !strings.Contains(msg, "legacy_event_schema = 3") {
			t.Errorf("legacy_event_schema = 3 with two event schemas: %d\n%s", code, msg)
		}
		os.WriteFile(filepath.Join(dir, "domainc.toml"), toml, 0o644)
		t.Chdir(ws)
	}
	// the Python layers storing events in version 3 (one schema; two, with the
	// upcast) pass mypy --strict like every generated layer
	// (TestPythonLayersStrictTypes; skipped without DOMAINC_MYPY)
	if mypy := os.Getenv("DOMAINC_MYPY"); schemas && mypy != "" {
		cache := t.TempDir()
		for _, name := range []string{"v1_schemas", "advice_renamed"} {
			for _, python := range []string{"3.9", ""} {
				args := []string{"--strict", "--cache-dir", cache, "-p", "acct_py"}
				if python != "" {
					args = append([]string{"--python-version", python}, args...)
				}
				cmd := exec.Command(mypy, args...)
				cmd.Dir = filepath.Join(ws, name)
				if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "Success: no issues found") {
					t.Errorf("%s: mypy --strict (python %q): %v\n%s", name, python, err, out)
				}
			}
		}
	}
	// one compilation for every layer (strict, as for every generated layer)
	cfg, _ := os.ReadFile(filepath.Join(root, "tests", "e2e", "testdata", "cleanarch", "tsconfig.json"))
	cfgs := strings.Replace(strings.Replace(string(cfg), `"rootDir": "gen"`, `"rootDir": "."`, 1), `["gen/**/*.ts"]`, `["*/ts/**/*.ts"]`, 1)
	if cfgs == string(cfg) {
		t.Fatal("the tsconfig of the clean architecture tests has changed")
	}
	os.WriteFile(filepath.Join(ws, "tsconfig.json"), []byte(cfgs), 0o644)
	run(t, ws, tsc, "-p", filepath.Join(ws, "tsconfig.json"))

	type line = map[string]any
	// one phase by the layer of `variant` in `lang` on `db`
	phase := func(lang, variant, db, what string) []line {
		var cmd *exec.Cmd
		if lang == "typescript" {
			cmd = exec.Command("node", filepath.Join(diff, "event_shapes.mjs"), filepath.Join(ws, "dist", variant, "ts"), db, what)
		} else {
			cmd = exec.Command("python3", "-I", "-B", filepath.Join(diff, "event_shapes.py"), filepath.Join(ws, variant), "acct_py", db, what)
		}
		var stderr strings.Builder
		cmd.Stderr = &stderr
		o, err := cmd.Output()
		if err != nil {
			t.Fatalf("%s %s %s: %v\n%s", lang, variant, what, err, stderr.String())
		}
		var ls []line
		for _, s := range strings.Split(strings.TrimSpace(string(o)), "\n") {
			var l line
			if err := json.Unmarshal([]byte(s), &l); err != nil {
				t.Fatalf("%s %s %s: %v: %s", lang, variant, what, err, s)
			}
			ls = append(ls, l)
		}
		return ls
	}
	step := func(ls []line, kind, id string) any {
		for _, l := range ls {
			if l["step"] == kind && (id == "" || l["id"] == id) {
				return l["r"]
			}
		}
		t.Fatalf("no %s %s in %v", kind, id, ls)
		return nil
	}
	thrown := func(r any) bool { m, ok := r.(map[string]any); return ok && m["thrown"] == true }
	// the layer refused the database when it opened it (ADR-0062: fingerprints)
	refused := func(ls []line) bool { return len(ls) == 1 && ls[0]["step"] == "open" && thrown(ls[0]["r"]) }
	ids := []string{"a1", "a2", "a3"}
	// The read phase damages every read model before it rebuilds them (the
	// position 100 past the stream; "held": the queries then). A rebuild
	// that cannot read the events of an aggregate leaves its read models as
	// they were (it does not discard them first); the other aggregates are
	// still rebuilt: their queries see every event read and the deposit.
	// ADR-0062: checkStoredEvents lists exactly the aggregates whose events
	// cannot be read, and refuses an event store without changesSince
	checked := func(lang, name string, got []line) {
		var want []any
		for _, id := range ids {
			if thrown(step(got, "events", id)) {
				want = append(want, id)
			}
		}
		c, ok := step(got, "check", "").(map[string]any)
		if !ok || c["aggregates"] != float64(len(ids)) || !reflect.DeepEqual(c["unreadable"], any(want)) && !(len(want) == 0 && len(c["unreadable"].([]any)) == 0) {
			t.Errorf("%s %s: checkStoredEvents: %v, want %d aggregates and unreadable %v", lang, name, step(got, "check", ""), len(ids), want)
		}
		if !thrown(step(got, "checkWithoutChanges", "")) {
			t.Errorf("%s %s: checkStoredEvents on an event store without changesSince did not throw", lang, name)
		}
	}
	rebuilt := func(lang, name string, got []line, fails string) {
		checked(lang, name, got)
		for _, id := range ids {
			q := step(got, "query", id)
			if strings.Contains(" "+fails+" ", " "+id+" ") {
				if !reflect.DeepEqual(q, step(got, "held", id)) {
					t.Errorf("%s %s: the rebuild could not read %s, and its read model changed: %v, before the rebuild %v", lang, name, id, q, step(got, "held", id))
				}
				continue
			}
			want := float64(len(step(got, "events", id).([]any)))
			if d, ok := step(got, "deposit", id).(map[string]any); ok && d["status"] == "accepted" {
				want++
			}
			if m, ok := q.(map[string]any); !ok || m["status"] != "ok" || m["position"] != want {
				t.Errorf("%s %s: the read model of %s was not rebuilt: %v, want the position %v", lang, name, id, q, want)
			}
		}
	}
	// the events of `id` the first version read, the deposits named `deposit`
	// (upcast to EventV2)
	upcastEvents := func(base []line, id, deposit string) []any {
		var want []any
		for _, e := range step(base, "events", id).([]any) {
			m := map[string]any{}
			for k, v := range e.(map[string]any) {
				m[k] = v
			}
			if m["kind"] == "deposited" {
				m["kind"] = deposit
			}
			want = append(want, m)
		}
		return want
	}
	// ADR-0065: the event schema recorded for events stored without one (nil: none)
	recorded := func(lang, variant, db string) any {
		ls := phase(lang, variant, db, "recorded")
		if len(ls) != 1 {
			t.Fatalf("%s %s recorded: %v", lang, variant, ls)
		}
		return ls[0]["recorded"]
	}
	// ADR-0065: the schema of the events stored without one, and how it was
	// decided, as checkStoredEvents gives it (nil: a layer declaring no schemas)
	legacyOf := func(got []line) any {
		c, _ := step(got, "check", "").(map[string]any)
		return c["legacy"]
	}
	legacyIs := func(schema float64, decided string) any { return map[string]any{"schema": schema, "decided": decided} }
	// a read without the schema of the events stored without one (to compare
	// reads of layers that decided it differently)
	withoutLegacy := func(got []line) []line {
		var out []line
		for _, l := range got {
			if r, ok := l["r"].(map[string]any); ok && l["step"] == "check" {
				c := map[string]any{}
				for k, v := range r {
					if k != "legacy" {
						c[k] = v
					}
				}
				l = line{"step": "check", "r": c}
			}
			out = append(out, l)
		}
		return out
	}
	opened := func(ls []line) bool { return len(ls) == 1 && ls[0]["step"] == "open" && !thrown(ls[0]["r"]) }
	// ADR-0065: events stored without a schema (version 2, written by v1,
	// which declares none; version 1, rewritten as layers before ADR-0062
	// stored them) are read in the schema recorded for them, and upcast
	legacySchemas := func(lang string, base []line, rs map[string][]line) {
		newDB := func() string { return filepath.Join(t.TempDir(), "app.db") }
		// the file never knew a schema, and the layer knows two: which one the
		// events are in is not known; refused, nothing recorded
		db := newDB()
		phase(lang, "v1", db, "write")
		if got := phase(lang, "advice", db, "open"); !refused(got) {
			t.Errorf("%s: events stored without a schema in a file that knew none, opened by advice (schemas 1 and 2): %v; expected the layer to refuse it", lang, got)
		}
		if r := recorded(lang, "advice", db); r != nil {
			t.Errorf("%s: the refused open recorded the schema %v for events stored without one", lang, r)
		}
		// the first layer declaring the schemas to open the file knows schema
		// 1 only: it records 1, and a layer of a later schema reads them
		// through the upcast (also where a constructor was renamed)
		for _, c := range []struct{ name, deposit string }{{"advice", "deposited"}, {"advice_renamed", "credited"}} {
			db := newDB()
			phase(lang, "v1", db, "write")
			if got := phase(lang, "v1_schemas", db, "open"); !opened(got) {
				t.Errorf("%s: the file of v1 opened by v1_schemas: %v; expected it to open", lang, got)
			}
			if r := recorded(lang, "v1_schemas", db); r != float64(1) {
				t.Errorf("%s: v1_schemas recorded the schema %v for events stored without one, want 1", lang, r)
			}
			got := phase(lang, c.name, db, "read")
			rs["legacy schema "+c.name] = got
			for _, id := range ids {
				if r, want := step(got, "events", id), upcastEvents(base, id, c.deposit); !reflect.DeepEqual(r, any(want)) {
					t.Errorf("%s %s: events stored without a schema (recorded 1) on %s, upcast: %v, want %v", lang, c.name, id, r, want)
				}
				if !reflect.DeepEqual(step(got, "query", id), step(base, "query", id)) {
					t.Errorf("%s %s: query on %s after the rebuild (events stored without a schema, upcast): %v, want %v", lang, c.name, id, step(got, "query", id), step(base, "query", id))
				}
			}
			rebuilt(lang, "legacy schema "+c.name, got, "")
			if l := legacyOf(got); !reflect.DeepEqual(l, legacyIs(1, "recorded")) {
				t.Errorf("%s %s: checkStoredEvents gives the schema of the events stored without one as %v, want 1, recorded", lang, c.name, l)
			}
			if r := recorded(lang, c.name, db); r != float64(1) {
				t.Errorf("%s %s: the schema recorded for events stored without one became %v, want 1", lang, c.name, r)
			}
		}
		// rows of version 1 (constructors by position): read in schema 1 and
		// upcast to the reordered EventV2. Before ADR-0065 the layer read them
		// as EventV2 by position: deposits as withdrawals (balance 12 -> 1)
		db = newDB()
		phase(lang, "v1", db, "write")
		phase(lang, "v1", db, "legacy")
		if got := phase(lang, "v1_schemas", db, "open"); !opened(got) {
			t.Errorf("%s: the file of v1 with rows of version 1 opened by v1_schemas: %v; expected it to open", lang, got)
		}
		got := phase(lang, "advice", db, "read")
		rs["legacy schema version 1"] = got
		for _, id := range ids {
			if r, want := step(got, "events", id), step(base, "events", id); !reflect.DeepEqual(r, want) {
				t.Errorf("%s: rows of version 1 on %s, read in schema 1 and upcast: %v, want %v", lang, id, r, want)
			}
			if !reflect.DeepEqual(step(got, "query", id), step(base, "query", id)) {
				t.Errorf("%s: query on %s after the rebuild (rows of version 1, upcast): %v, want %v", lang, id, step(got, "query", id), step(base, "query", id))
			}
		}
		// a new file has no events stored without a schema: 0 is recorded
		db = newDB()
		if got := phase(lang, "advice", db, "open"); !opened(got) {
			t.Errorf("%s: a new file opened by advice: %v; expected it to open", lang, got)
		}
		if r := recorded(lang, "advice", db); r != float64(0) {
			t.Errorf("%s: advice recorded the schema %v for the events stored without one of a new file, want 0", lang, r)
		}
		// a declaration does not change a record: refused, the record kept
		if got := phase(lang, "advice_declared", db, "open"); !refused(got) {
			t.Errorf("%s: a file recording 0, opened by a layer declaring legacy_event_schema = 1: %v; expected the layer to refuse it", lang, got)
		}
		if r := recorded(lang, "advice", db); r != float64(0) {
			t.Errorf("%s: the refused declaration changed the record to %v", lang, r)
		}
		// the declaration is recorded where nothing is (the file of v1 read by
		// advice_declared in the loop above: here, the record it leaves)
		db = newDB()
		phase(lang, "v1", db, "write")
		if got := phase(lang, "advice_declared", db, "open"); !opened(got) {
			t.Errorf("%s: the file of v1 opened by advice_declared: %v; expected it to open", lang, got)
		}
		if r := recorded(lang, "advice_declared", db); r != float64(1) {
			t.Errorf("%s: advice_declared recorded %v for the events stored without one, want 1 (declared)", lang, r)
		}
	}
	reads := map[string]map[string][]line{} // language -> case -> read
	for _, lang := range []string{"typescript", "python"} {
		reads[lang] = map[string][]line{}
		fresh := func() string { return filepath.Join(t.TempDir(), "app.db") }
		// the first version reading what it wrote: what every aggregate is
		db := fresh()
		for _, l := range phase(lang, "v1", db, "write") {
			if l["status"] != "accepted" {
				t.Fatalf("%s: the first version did not accept its commands: %v", lang, l)
			}
		}
		base := phase(lang, "v1", db, "read")
		reads[lang]["v1"] = base
		rebuilt(lang, "v1", base, "")
		if l := legacyOf(base); l != nil {
			t.Errorf("%s: checkStoredEvents of a layer declaring no event schemas gives %v for the events stored without one", lang, l)
		}
		for _, name := range names {
			v := eventShapeVariants[name]
			if name == "v1" {
				continue
			}
			db := fresh()
			phase(lang, "v1", db, "write")
			got := phase(lang, name, db, "read")
			reads[lang][name] = got
			if v.legacyRefused {
				if !refused(got) {
					t.Errorf("%s %s: the file of the first version (events stored without a schema): %v; expected the layer to refuse it (ADR-0065)", lang, name, got)
				}
				continue
			}
			var wantLegacy any
			if strings.Contains(v.toml, "legacy_event_schema = 1") {
				wantLegacy = legacyIs(1, "declared")
			} else if strings.Contains(v.toml, "event_schemas") {
				wantLegacy = legacyIs(1, "inferred")
			}
			if l := legacyOf(got); !reflect.DeepEqual(l, wantLegacy) {
				t.Errorf("%s %s: checkStoredEvents gives the schema of the events stored without one as %v, want %v", lang, name, l, wantLegacy)
			}
			for _, id := range ids {
				r, want := step(got, "events", id), step(base, "events", id)
				fails := strings.Contains(" "+v.fails+" ", " "+id+" ")
				switch {
				case thrown(r) && fails:
					if !thrown(step(got, "deposit", id)) {
						t.Errorf("%s %s: %s cannot be read, but a command on it did not fail", lang, name, id)
					}
				case thrown(r):
					t.Errorf("%s %s: %s cannot be read; expected to be read as written", lang, name, id)
				case !reflect.DeepEqual(r, want):
					t.Errorf("%s %s: %s READ AS OTHER EVENTS (silently):\n  written: %v\n  read:    %v", lang, name, id, want, r)
				case fails:
					t.Errorf("%s %s: %s was read as written; expected the read to fail", lang, name, id)
				}
			}
			rebuilt(lang, name, got, v.fails)
			if v.fails == "" {
				if rb := step(got, "rebuild", ""); thrown(rb) {
					t.Errorf("%s %s: the rebuild failed", lang, name)
				}
				if v.sameMeaning {
					for _, id := range ids {
						if !reflect.DeepEqual(step(got, "query", id), step(base, "query", id)) {
							t.Errorf("%s %s: query on %s after the rebuild: %v, want %v", lang, name, id, step(got, "query", id), step(base, "query", id))
						}
					}
				}
			} else if rb := step(got, "rebuild", ""); !thrown(rb) {
				t.Errorf("%s %s: the rebuild did not fail", lang, name)
			}
		}
		if schemas {
			// ADR-0062: a layer declaring its event schemas stores events in
			// version 3 with the schema; a later schema reads them through the
			// upcast (also where a constructor was renamed)
			db = fresh()
			for _, l := range phase(lang, "v1_schemas", db, "write") {
				if l["status"] != "accepted" {
					t.Fatalf("%s: v1_schemas did not accept its commands: %v", lang, l)
				}
			}
			own := phase(lang, "v1_schemas", db, "read")
			reads[lang]["schemas"] = own
			if !reflect.DeepEqual(withoutLegacy(own), withoutLegacy(base)) {
				t.Errorf("%s: events of schema 1 read by the layer that wrote them:\n  %v\nwant\n  %v", lang, own, base)
			}
			// ADR-0065: its first open of the new file recorded 1 (it knows schema 1 only)
			if l := legacyOf(own); !reflect.DeepEqual(l, legacyIs(1, "recorded")) {
				t.Errorf("%s: v1_schemas on its own file: the schema of the events stored without one is %v, want 1, recorded", lang, l)
			}
			for _, c := range []struct{ name, deposit string }{{"advice", "deposited"}, {"advice_renamed", "credited"}} {
				db := fresh()
				phase(lang, "v1_schemas", db, "write")
				got := phase(lang, c.name, db, "read")
				reads[lang]["schemas "+c.name] = got
				for _, id := range ids {
					want := upcastEvents(base, id, c.deposit)
					if r := step(got, "events", id); !reflect.DeepEqual(r, any(want)) {
						t.Errorf("%s %s: events of schema 1 on %s, upcast: %v, want %v", lang, c.name, id, r, want)
					}
					if !reflect.DeepEqual(step(got, "query", id), step(base, "query", id)) {
						t.Errorf("%s %s: query on %s after the rebuild (schema 1 upcast): %v, want %v", lang, c.name, id, step(got, "query", id), step(base, "query", id))
					}
				}
				rebuilt(lang, "schemas "+c.name, got, "")
			}
			// refused, not misread: a layer that does not know the event
			// schemas, a layer of an earlier schema, and a layer whose schema 1
			// has another type refuse the database when they open it (the
			// fingerprints recorded); without the fingerprints (a file of a
			// layer before them) every event read fails
			for _, c := range [][2]string{{"v1_schemas", "v1"}, {"advice", "v1_schemas"}, {"v1_schemas", "changed_schemas"}} {
				db := fresh()
				phase(lang, c[0], db, "write")
				if got := phase(lang, c[1], db, "read"); !refused(got) {
					t.Errorf("%s: a database written by %s, opened by %s: %v; expected the layer to refuse it", lang, c[0], c[1], got)
				}
				phase(lang, c[0], db, "forget")
				got := phase(lang, c[1], db, "read")
				reads[lang]["refused "+c[0]+" by "+c[1]] = got
				for _, id := range ids {
					if !thrown(step(got, "events", id)) || !thrown(step(got, "deposit", id)) {
						t.Errorf("%s: events written by %s read by %s on %s: %v; expected the read to fail", lang, c[0], c[1], id, step(got, "events", id))
					}
				}
				if !thrown(step(got, "rebuild", "")) {
					t.Errorf("%s: events written by %s, the rebuild by %s did not fail", lang, c[0], c[1])
				}
			}
			// a file without the table of fingerprints is opened, and recorded
			db = fresh()
			phase(lang, "v1_schemas", db, "write")
			phase(lang, "v1_schemas", db, "forget")
			if got := phase(lang, "v1_schemas", db, "read"); !reflect.DeepEqual(withoutLegacy(got), withoutLegacy(own)) || !reflect.DeepEqual(legacyOf(got), legacyIs(1, "inferred")) {
				t.Errorf("%s: a file without fingerprints read by v1_schemas (the schema of the events stored without one inferred again):\n  %v\nwant\n  %v", lang, got, own)
			}
			if got := phase(lang, "changed_schemas", db, "read"); !refused(got) {
				t.Errorf("%s: a file whose fingerprints were recorded again, opened by changed_schemas: %v; expected the layer to refuse it", lang, got)
			}
			legacySchemas(lang, base, reads[lang])
			continue
		}
		// rows written before ADR-0062 (version 1): read and appended to by the
		// first version; a file then holds both shapes, and is read again
		db = fresh()
		phase(lang, "v1", db, "write")
		phase(lang, "v1", db, "legacy")
		legacy := phase(lang, "v1", db, "read")
		reads[lang]["legacy"] = legacy
		if !reflect.DeepEqual(legacy, base) {
			t.Errorf("%s: rows of version 1 read by the first version:\n  %v\nwant\n  %v", lang, legacy, base)
		}
		// the first read appended a deposit of 1 (version 2) where it was accepted
		again := phase(lang, "v1", db, "read")
		for _, id := range ids {
			want := step(base, "events", id).([]any)
			if d, ok := step(legacy, "deposit", id).(map[string]any); ok && d["status"] == "accepted" {
				want = append(append([]any{}, want...), map[string]any{"kind": "deposited", "amount": "1"})
			}
			if !reflect.DeepEqual(step(again, "events", id), want) {
				t.Errorf("%s: a file with rows of both versions, %s: %v, want %v", lang, id, step(again, "events", id), want)
			}
		}
		// known (ADR-0062): rows of version 1 are still read by position
		db = fresh()
		phase(lang, "v1", db, "write")
		phase(lang, "v1", db, "legacy")
		old := phase(lang, "ctor_reordered", db, "read")
		reads[lang]["legacy reordered"] = old
		if first := step(old, "events", "a1"); thrown(first) || first.([]any)[0].(map[string]any)["kind"] != "withdrew" {
			t.Errorf("%s: rows of version 1 read by the reordered version: %v; expected the known misreading (deposited read as withdrew)", lang, first)
		}
	}
	// ADR-0062: the fingerprints are the same in both languages: what one
	// records, the other accepts (or refuses) as its own would
	if schemas {
		for _, w := range [][2]string{{"typescript", "python"}, {"python", "typescript"}} {
			db := filepath.Join(t.TempDir(), "app.db")
			phase(w[0], "v1_schemas", db, "write")
			if got := phase(w[1], "advice", db, "read"); !reflect.DeepEqual(got, reads[w[1]]["schemas advice"]) {
				t.Errorf("fingerprints recorded by %s, opened by %s (advice):\n  %v\nwant\n  %v", w[0], w[1], got, reads[w[1]]["schemas advice"])
			}
			if got := phase(w[1], "changed_schemas", db, "read"); !refused(got) {
				t.Errorf("fingerprints recorded by %s, opened by %s (changed_schemas): %v; expected the layer to refuse it", w[0], w[1], got)
			}
			// ADR-0065: the schema one records for events stored without one,
			// the other reads them in
			db = filepath.Join(t.TempDir(), "app.db")
			phase(w[0], "v1", db, "write")
			phase(w[0], "v1_schemas", db, "open")
			if got := phase(w[1], "advice_renamed", db, "read"); !reflect.DeepEqual(got, reads[w[1]]["legacy schema advice_renamed"]) {
				t.Errorf("the schema of events stored without one recorded by %s, read by %s (advice_renamed):\n  %v\nwant\n  %v", w[0], w[1], got, reads[w[1]]["legacy schema advice_renamed"])
			}
		}
		// ADR-0065: the tests above detect a layer that records its own
		// schema for events stored without one when the file never knew one
		// (the condition of the inference removed)
		for _, m := range []struct {
			lang, file string
			edits      [][2]string
		}{
			{"typescript", filepath.Join(ws, "dist", "advice", "ts", "adapters", "gateways", "sqlite.js"),
				[][2]string{{"known.every((v) => v === 1) : k === 1", "true : true"}, {`return record(1, "inferred");`, `return record(k, "inferred");`}}},
			{"python", filepath.Join(ws, "advice", "acct_py", "adapters", "gateways", "sqlite.py"),
				[][2]string{{"all(v == 1 for v in known) if known else k == 1", "True"}, {`return record(1, "inferred")`, `return record(k, "inferred")`}}},
		} {
			src, err := os.ReadFile(m.file)
			if err != nil {
				t.Fatal(err)
			}
			mutated := string(src)
			for _, e := range m.edits {
				if !strings.Contains(mutated, e[0]) {
					t.Fatalf("%s: the mutation does not apply (%q not in %s)", m.lang, e[0], m.file)
				}
				mutated = strings.Replace(mutated, e[0], e[1], 1)
			}
			os.WriteFile(m.file, []byte(mutated), 0o644)
			db := filepath.Join(t.TempDir(), "app.db")
			phase(m.lang, "v1", db, "write")
			got := phase(m.lang, "advice", db, "open")
			os.WriteFile(m.file, src, 0o644)
			if refused(got) {
				t.Errorf("%s: a layer recording its own schema for events stored without one still refused the file: the mutation is not detected", m.lang)
			} else if r := recorded(m.lang, "v1", db); r != float64(2) {
				t.Errorf("%s: the mutated layer recorded %v, want 2 (its own schema)", m.lang, r)
			}
		}
	}
	// the two languages behave the same
	for name, ts := range reads["typescript"] {
		if !reflect.DeepEqual(ts, reads["python"][name]) {
			t.Errorf("%s: TypeScript and Python differ:\n  typescript: %v\n  python:     %v", name, ts, reads["python"][name])
		}
	}
}

// One version of the account spec: the event type and what depends on it.
type eventShapeVariant struct {
	event, evolve, dep, wd string
	extra, tail, toml      string // declarations after the event type; at the end; more of domainc.toml
	ir                     string // more IR definitions (`, "Acct.x"`)
	fails                  string // the aggregates whose events cannot be read (space separated); empty: all are read as written
	sameMeaning            bool   // the read model means the same (queries after the rebuild equal the first version's)
	legacyRefused          bool   // ADR-0065: refuses the file of the first version (events stored without a schema; which one is not known)
}

const eventShapeBaseEvent = "inductive Event where\n  | deposited (amount : Nat)\n  | withdrew (amount : Nat)\n  | closed\n  deriving DecidableEq, Repr"
const eventShapeBaseEvolve = "  | .deposited a => { balance := s.balance + a, closed := s.closed }\n  | .withdrew a => { balance := s.balance - a, closed := s.closed }\n  | .closed => { balance := s.balance, closed := true }"

func (v eventShapeVariant) spec() string {
	or := func(s, d string) string {
		if s == "" {
			return d
		}
		return s
	}
	evType := "Event"
	if strings.Contains(v.extra, "EventV2") {
		evType = "EventV2"
	}
	return strings.NewReplacer(
		"EVENT", or(v.event, eventShapeBaseEvent), "EXTRA", v.extra, "EVOLVE", or(v.evolve, eventShapeBaseEvolve),
		"DEP", or(v.dep, ".deposited c.amount"), "WD", or(v.wd, ".withdrew c.amount"), "EVTYPE", evType, "TAIL", v.tail,
	).Replace(`import DomainC.Model.DataDecider
namespace Acct
open DomainC

structure State where
  balance : Nat
  closed : Bool
  deriving DecidableEq, Repr

inductive Op where | deposit | withdraw | close
  deriving DecidableEq, Repr

structure Command where
  op : Op
  amount : Nat
  deriving DecidableEq, Repr

EVENT
EXTRA
inductive Error where | zero | insufficient | isClosed
  deriving DecidableEq, Repr

def initial : State := { balance := 0, closed := false }

def decide (s : State) (c : Command) : Except Error (List EVTYPE) :=
  if s.closed then .error .isClosed
  else match c.op with
    | .deposit => if c.amount = 0 then .error .zero else .ok [DEP]
    | .withdraw => if c.amount = 0 then .error .zero else if s.balance < c.amount then .error .insufficient else .ok [WD]
    | .close => .ok [.closed]

def evolve (s : State) (e : EVTYPE) : State :=
  match e with
EVOLVE

def replay (h : List EVTYPE) : State := h.foldl (fun s e => evolve s e) initial

def balanceOf (s : State) : Nat := s.balance

def decider : DataDecider State Command Error EVTYPE := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List EVTYPE) : replay h = decider.replay h := rfl
TAIL
end Acct
`)
}

const eventShapeToml = `schema_version = 1
[project]
root = "."
entry = "Acct"
[compiler]
verification = "strict"
[output]
target = "typescript"
dir = "generated"
[trust]
run_project_lean = true
[[domain]]
name = "Acct"
module = "Acct"
source = "spec/Acct.lean"
data_decider = true
safety = ["Acct.replay_eq"]
ir_decls = ["Acct.initial", "Acct.decide", "Acct.evolve", "Acct.replay", "Acct.balanceOf"]
projections = ["acct", "Acct.initial", "Acct.evolve"]
queries = ["acct", "Acct.balanceOf"]
`

var eventShapeVariants = map[string]eventShapeVariant{
	"v1": {sameMeaning: true},
	"field_added": {event: strings.Replace(eventShapeBaseEvent, "deposited (amount : Nat)", "deposited (amount : Nat) (note : Nat)", 1),
		evolve: strings.Replace(eventShapeBaseEvolve, ".deposited a =>", ".deposited a _ =>", 1), dep: ".deposited c.amount 0", fails: "a1 a2 a3"},
	"field_removed": {event: strings.Replace(eventShapeBaseEvent, "withdrew (amount : Nat)", "withdrew", 1),
		evolve: strings.Replace(eventShapeBaseEvolve, ".withdrew a => { balance := s.balance - a,", ".withdrew => { balance := s.balance,", 1), wd: ".withdrew", fails: "a1"},
	"field_renamed": {event: strings.Replace(eventShapeBaseEvent, "deposited (amount : Nat)", "deposited (value : Nat)", 1), fails: "a1 a2 a3"},
	// the amount becomes an Int: the stored decimal is read as the same number
	"field_type": {event: strings.Replace(eventShapeBaseEvent, "deposited (amount : Nat)", "deposited (amount : Int)", 1),
		evolve: strings.Replace(eventShapeBaseEvolve, ".deposited a => { balance := s.balance + a,", ".deposited _ => { balance := s.balance,", 1), dep: ".deposited (Int.ofNat c.amount)"},
	"ctor_added_last": {event: strings.Replace(eventShapeBaseEvent, "  | closed\n", "  | closed\n  | reopened\n", 1),
		evolve: eventShapeBaseEvolve + "\n  | .reopened => { balance := s.balance, closed := false }", sameMeaning: true},
	"ctor_added_first": {event: strings.Replace(eventShapeBaseEvent, "  | deposited", "  | opened\n  | deposited", 1),
		evolve: "  | .opened => s\n" + eventShapeBaseEvolve, sameMeaning: true},
	// before ADR-0062: the withdrawal was read as a fee
	"ctor_added_middle": {event: strings.Replace(eventShapeBaseEvent, "  | withdrew", "  | fee (amount : Nat)\n  | withdrew", 1),
		evolve: strings.Replace(eventShapeBaseEvolve, "  | .withdrew", "  | .fee a => { balance := s.balance - a, closed := s.closed }\n  | .withdrew", 1), sameMeaning: true},
	"ctor_removed": {event: strings.Replace(eventShapeBaseEvent, "  | withdrew (amount : Nat)\n", "", 1),
		evolve: strings.Replace(eventShapeBaseEvolve, "  | .withdrew a => { balance := s.balance - a, closed := s.closed }\n", "", 1), wd: ".closed", fails: "a1"},
	// before ADR-0062: the withdrawal was read as a deposit by card (balance 12 -> 19)
	"ctor_split": {event: strings.Replace(eventShapeBaseEvent, "  | deposited (amount : Nat)", "  | depositedCash (amount : Nat)\n  | depositedCard (amount : Nat)", 1),
		evolve: strings.Replace(eventShapeBaseEvolve, "  | .deposited a => { balance := s.balance + a, closed := s.closed }", "  | .depositedCash a => { balance := s.balance + a, closed := s.closed }\n  | .depositedCard a => { balance := s.balance + a, closed := s.closed }", 1),
		dep:    ".depositedCash c.amount", fails: "a1 a2 a3"},
	// before ADR-0062: deposits read as withdrawals and the reverse (balance 12 -> 1)
	"ctor_reordered": {event: "inductive Event where\n  | withdrew (amount : Nat)\n  | deposited (amount : Nat)\n  | closed\n  deriving DecidableEq, Repr", sameMeaning: true},
	// before ADR-0062 read as written (the name was not stored); now refused
	"ctor_renamed": {event: strings.ReplaceAll(eventShapeBaseEvent, "deposited", "credited"), evolve: strings.ReplaceAll(eventShapeBaseEvolve, ".deposited", ".credited"),
		dep: ".credited c.amount", fails: "a1 a2 a3"},
	// ADR-0028's advice: the old Event kept as version 1, a reordered EventV2
	// with a proved upcast. Before ADR-0062 the layer did not use the upcast
	// and read old events by position (balance 12 -> 1). ADR-0065: it refuses
	// the file of the first version (events stored without a schema, and the
	// file never knew one: which schema they are in is not known)
	"advice": {extra: adviceEventV2("deposited"), tail: adviceTail, toml: adviceToml, ir: `, "Acct.upcast"`, sameMeaning: true, legacyRefused: true},
	// ADR-0062: the same with a renamed constructor; only the upcast reads
	// events stored with the first schema (version 3), or without a schema
	// once their schema is recorded (ADR-0065)
	"advice_renamed": {extra: adviceEventV2("credited"), tail: adviceTail, toml: adviceToml, ir: `, "Acct.upcast"`,
		evolve: strings.ReplaceAll(eventShapeBaseEvolve, ".deposited", ".credited"), dep: ".credited c.amount", fails: "a1 a2 a3", legacyRefused: true},
	// ADR-0065: advice declaring the schema of the events stored without one
	// (legacy_event_schema = 1): it reads the file of the first version
	// through the upcast
	"advice_declared": {extra: adviceEventV2("deposited"), tail: adviceTail, toml: adviceToml + "legacy_event_schema = 1\n", ir: `, "Acct.upcast"`, sameMeaning: true},
	// ADR-0062: the first version declaring its event schema: it stores events
	// in version 3 with schema 1
	"v1_schemas": {toml: "event_schemas = [\"Acct.Event\"]\n", sameMeaning: true},
	// ADR-0062: schema 1 declared with another type (a field added): its
	// fingerprint differs from the one v1_schemas records
	"changed_schemas": {event: strings.Replace(eventShapeBaseEvent, "deposited (amount : Nat)", "deposited (amount : Nat) (note : Nat)", 1),
		evolve: strings.Replace(eventShapeBaseEvolve, ".deposited a =>", ".deposited a _ =>", 1), dep: ".deposited c.amount 0",
		toml: "event_schemas = [\"Acct.Event\"]\n", fails: "a1 a2 a3"},
}

// ADR-0028's advice: the old Event kept as schema 1, EventV2 (reordered; the
// deposit named `deposit`) with a proved upcast
func adviceEventV2(deposit string) string {
	return strings.ReplaceAll(`
inductive EventV2 where
  | withdrew (amount : Nat)
  | DEP (amount : Nat)
  | closed
  deriving DecidableEq, Repr

def upcast (e : Event) : EventV2 :=
  match e with
  | .deposited a => .DEP a
  | .withdrew a => .withdrew a
  | .closed => .closed

`, "DEP", deposit)
}

const adviceTail = `
def replayV1 (h : List Event) : State := h.foldl (fun s e => evolve s (upcast e)) initial

theorem upcast_compatible (h : List Event) : replay (h.map upcast) = replayV1 h := by
  simp [replay, replayV1, List.foldl_map]
`

const adviceToml = "event_schemas = [\"Acct.Event\", \"Acct.EventV2\"]\nupcasts = [\"Acct.upcast_compatible\"]\n"
