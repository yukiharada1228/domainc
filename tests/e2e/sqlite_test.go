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

// ADR-0057: the generated SQLite gateways. They pass the conformance kit
// (ADR-0056) in TypeScript and Python, also with several connections; several
// processes writing at once keep the stream a valid history; a process killed
// before any of its SQL statements leaves the stores in a state the runtime
// model reaches, and a new process carries on to the same end.
//
// ADR-0060: one test took longest of all (384s on macOS in CI); it is split
// so that none is heavy. TestSqliteAdapters keeps the kit, the processes
// other than the killed ones and the mutations they detect on the domain
// where mutations are tried; TestSqliteAdaptersTrickyToggle the same on the
// other two domains; the killed processes and the mutations only they
// detect have tests of their own, per domain and language.
func TestSqliteAdapters(t *testing.T) {
	sqliteAdapters(t, []string{"subscription"}, sqlitePart{kit: true})
}

// The kit and the processes other than the killed ones on the domain with two
// read models (the race mutation) and on the one without read models.
func TestSqliteAdaptersTrickyToggle(t *testing.T) {
	sqliteAdapters(t, []string{"tricky", "toggle"}, sqlitePart{kit: true})
}

// A process killed before each of its SQL statements (one process per
// statement, twice), on the domain with read models, in TypeScript.
func TestSqliteAdaptersCrashSubscriptionTypeScript(t *testing.T) {
	sqliteAdapters(t, []string{"subscription"}, sqlitePart{crash: []string{"typescript"}})
}

// The same in Python.
func TestSqliteAdaptersCrashSubscriptionPython(t *testing.T) {
	sqliteAdapters(t, []string{"subscription"}, sqlitePart{crash: []string{"python"}})
}

// The same on the domain without read models, in both languages.
func TestSqliteAdaptersCrashToggle(t *testing.T) {
	sqliteAdapters(t, []string{"toggle"}, sqlitePart{crash: []string{"typescript", "python"}})
}

// The mutations only killed processes detect (writes that are not one
// transaction), in TypeScript.
func TestSqliteAdaptersCrashMutationsTypeScript(t *testing.T) {
	sqliteAdapters(t, []string{"subscription"}, sqlitePart{crashMutations: []string{"typescript"}})
}

// The same in Python.
func TestSqliteAdaptersCrashMutationsPython(t *testing.T) {
	sqliteAdapters(t, []string{"subscription"}, sqlitePart{crashMutations: []string{"python"}})
}

// What a test of the SQLite gateways runs (on the domains named).
type sqlitePart struct {
	// the kit, the processes race, rebuild, stale and legacy, the mutations
	// the kit or those processes detect, and the kit after restoring the
	// sources (Python)
	kit bool
	// the languages in which processes are killed before each SQL statement
	// (on the domains where that test runs)
	crash []string
	// the languages of the mutations the killed processes detect (crash,
	// crash-rebuild; on the domain where mutations are tried), and then the
	// kit after restoring the sources (Python)
	crashMutations []string
}

func sqliteAdapters(t *testing.T, names []string, part sqlitePart) {
	has := func(langs []string, lang string) bool {
		for _, l := range langs {
			if l == lang {
				return true
			}
		}
		return false
	}
	root := repoRoot(t)
	data := filepath.Join(root, "tests", "e2e", "testdata", "cleanarch")
	tsc := filepath.Join(root, "tests", "ts", "node_modules", ".bin", "tsc")
	shapes := filepath.Join("tests", "e2e", "testdata", "cleanarch-shapes")
	diff := filepath.Join(root, "tests", "differential")
	type result struct {
		Ok                             bool
		Problems                       []string
		Traces, Steps, Failures        int
		Checks                         map[string]string
		Accepted, Conflict             int
		Statements, KilledRuns         int
		AppliedButNotReplied, Commands int
		OneId                          []string
		Aggregates                     int
		Damaged, Version               int
	}
	parse := func(out []byte) result {
		var r result
		lines := strings.Split(strings.TrimSpace(string(out)), "\n")
		json.Unmarshal([]byte(lines[len(lines)-1]), &r)
		return r
	}
	for _, d := range []struct {
		name    string
		entry   []string
		project string
		models  []string
		crash   bool // run the kill-at-every-statement test (one process per statement, twice)
		races   bool // the domain accepts enough commands for conflicts to be certain
		mutate  bool
	}{
		{"subscription", []string{"--entry", "Domain.Subscription"}, "", []string{"billing"}, true, false, true},
		{"tricky", []string{"--entry", "Tricky"}, shapes, []string{"tally", "total"}, false, true, false},
		{"toggle", []string{"--entry", "Toggle"}, shapes, nil, true, true, false},
	} {
		if !has(names, d.name) {
			continue
		}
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
		// the gateways exist; those of the query side only with read models
		for f, always := range map[string]bool{"sqlite": true, "sqlite_event_store": true, "sqlite_read_model_store": false, "sqlite_checkpoint_store": false} {
			for _, p := range []string{filepath.Join(ws, "ts", "gen", "adapters", "gateways", f+".ts"), filepath.Join(ws, pkg, "adapters", "gateways", f+".py")} {
				_, err := os.Stat(p)
				if (err == nil) != (always || len(d.models) > 0) {
					t.Errorf("%s: %s present=%v", d.name, p, err == nil)
				}
			}
		}
		fixtures := filepath.Join(ws, "fixtures", d.name+".runtime.fixtures.json")
		os.Remove(filepath.Join(ws, "ts", "gen", "domainc-manifest.json"))
		cfg, _ := os.ReadFile(filepath.Join(data, "tsconfig.json"))
		os.WriteFile(filepath.Join(ws, "ts", "tsconfig.json"), cfg, 0o644)
		// strict tsc, without Node's types: the layout does not import node:sqlite
		run(t, filepath.Join(ws, "ts"), tsc, "-p", filepath.Join(ws, "ts", "tsconfig.json"))
		dist := filepath.Join(ws, "ts", "dist")
		clean := func() {
			// compiled bytecode of an earlier (mutated) source must not be reused
			exec.Command("find", filepath.Join(ws, pkg), "-name", "__pycache__", "-prune", "-exec", "rm", "-rf", "{}", ";").Run()
		}
		// only: "" for the whole kit, "fingerprints" for that check alone (ADR-0062)
		kitOnly := map[string]func(only string) result{
			"typescript": func(only string) result {
				out, _ := exec.Command("node", filepath.Join(diff, "runtime_conformance.mjs"), dist, fixtures, filepath.Join(diff, "sqlite_subjects.mjs"), "sqlite", only).Output()
				return parse(out)
			},
			"python": func(only string) result {
				clean()
				out, _ := exec.Command("python3", "-I", filepath.Join(diff, "runtime_conformance.py"), ws, pkg, fixtures, filepath.Join(diff, "sqlite_subjects.py"), "sqlite", only).Output()
				return parse(out)
			},
		}
		kit := map[string]func() result{
			"typescript": func() result { return kitOnly["typescript"]("") },
			"python":     func() result { return kitOnly["python"]("") },
		}
		processes := func(lang, mode string) result {
			var out []byte
			if lang == "typescript" {
				out, _ = exec.Command("node", filepath.Join(diff, "sqlite_processes.mjs"), mode, dist, fixtures).Output()
			} else {
				clean()
				out, _ = exec.Command("python3", "-I", filepath.Join(diff, "sqlite_processes.py"), mode, ws, pkg, fixtures).Output()
			}
			return parse(out)
		}
		for _, lang := range []string{"typescript", "python"} {
			if part.kit {
				// the kit: every trace, and every check that can be made from outside
				// (the stores can be reopened, so durability and other connections are checked)
				r := kit[lang]()
				if !r.Ok || r.Failures != 0 || r.Traces == 0 || r.Steps == 0 {
					t.Errorf("%s %s: the SQLite gateways do not pass the conformance kit: %+v", d.name, lang, r)
				}
				for id, status := range r.Checks {
					want := "passed"
					if id == "readModelStore.damageDetected" || (id == "checkpointStore.roundTrip" && len(d.models) == 0) {
						want = "skipped"
					}
					if status != want {
						t.Errorf("%s %s: check %s is %s, want %s", d.name, lang, id, status, want)
					}
				}
				for _, id := range []string{"traces", "eventSchemas.fingerprints", "eventSchemas.legacy", "eventStore.allOrNothing", "eventStore.conditionalAppend", "eventStore.versionCountsEvents", "eventStore.durable", "eventStore.commandIds", "eventStore.refusals", "eventStore.sagaIds", "eventStore.changes"} {
					if r.Checks[id] != "passed" {
						t.Errorf("%s %s: check %s did not run: %v", d.name, lang, id, r.Checks)
					}
				}
				for _, m := range d.models {
					for _, c := range []string{"conditionalSave", "durable", "discard", "generation"} {
						if r.Checks["readModelStore."+m+"."+c] != "passed" {
							t.Errorf("%s %s: check readModelStore.%s.%s did not run: %v", d.name, lang, m, c, r.Checks)
						}
					}
				}
				// several processes, each on its own connection, on one aggregate
				race := processes(lang, "race")
				if !race.Ok || race.Accepted == 0 || len(race.OneId) != 4 {
					t.Errorf("%s %s: processes writing at the same time: %+v", d.name, lang, race)
				}
				if d.races && race.Conflict == 0 {
					t.Errorf("%s %s: no command met a conflict (no race took place): %+v", d.name, lang, race)
				}
				// ADR-0058: read models damaged with SQL behind the gateways (a wrong
				// position; a row that cannot be read) are rebuilt from the events
				if rebuilt := processes(lang, "rebuild"); !rebuilt.Ok || (len(d.models) > 0 && rebuilt.Aggregates != 2) {
					t.Errorf("%s %s: rebuilding damaged read models: %+v", d.name, lang, rebuilt)
				}
				if len(d.models) > 0 && r.Checks["layers.rebuild"] != "passed" {
					t.Errorf("%s %s: check layers.rebuild did not run: %v", d.name, lang, r.Checks)
				}
				// ADR-0059: a process that read a damaged read model before a rebuild
				// (another process) saves after it: refused, the read model stays the
				// projection. What it held was at the stored position.
				if stale := processes(lang, "stale"); !stale.Ok || (len(d.models) > 0 && stale.Damaged == 0) {
					t.Errorf("%s %s: a save from before a rebuild: %+v", d.name, lang, stale)
				}
				// ADR-0059: a database file of before generations is opened and used as it is
				if legacy := processes(lang, "legacy"); !legacy.Ok || legacy.Version == 0 {
					t.Errorf("%s %s: a database file of before generations: %+v", d.name, lang, legacy)
				}
			}
			// a process killed before each of its SQL statements
			if d.crash && has(part.crash, lang) {
				crash := processes(lang, "crash")
				if !crash.Ok || crash.Statements == 0 || crash.KilledRuns != crash.Statements || crash.Accepted < 3 ||
					(len(d.models) > 0 && crash.AppliedButNotReplied == 0) {
					t.Errorf("%s %s: processes killed in the middle: %+v", d.name, lang, crash)
				}
			}
		}
		// the tests notice gateways that leave the requirements. The mutation of
		// the race needs a domain where conflicts are certain: it is tried where
		// the sound gateways were just seen to meet conflicts (d.races); a domain
		// with few accepted commands may run without any, and would let it pass.
		for _, mu := range []struct {
			lang, file string
			edits      [][2]string
			by         string // "kit:<check>", "fingerprints:<check>" or "legacy:<check>" (that check of the kit alone), or a mode of sqlite_processes
			on         bool   // whether it is tried on this domain
		}{
			// an append without the version check (the primary key then refuses the second writer: an error, not a conflict)
			{"typescript", "ts/dist/adapters/gateways/sqlite_event_store.js", [][2]string{{"if (actual !== expectedVersion)", "if (false)"}}, "kit:eventStore.conditionalAppend", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_event_store.py", [][2]string{{"if actual != expected_version:", "if False:"}}, "kit:eventStore.conditionalAppend", d.mutate},
			// ADR-0062: a check that does not compare the recorded fingerprints
			{"typescript", "ts/dist/adapters/gateways/sqlite.js", [][2]string{{"if (mine.sha256 !== recorded)", "if (false)"}}, "fingerprints:eventSchemas.fingerprints", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite.py", [][2]string{{"if mine.sha256 != recorded:", "if False:"}}, "fingerprints:eventSchemas.fingerprints", d.mutate},
			// ADR-0065: a record of the schema of events stored without one that is not compared with the declaration
			{"typescript", "ts/dist/adapters/gateways/sqlite.js", [][2]string{{"legacy.declared !== recorded", "false"}}, "legacy:eventSchemas.legacy", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite.py", [][2]string{{"declared is not None and declared != recorded", "False"}}, "legacy:eventSchemas.legacy", d.mutate},
			{"typescript", "ts/dist/adapters/gateways/sqlite_event_store.js", [][2]string{{"if (actual !== expectedVersion)", "if (false)"}}, "race", d.races && len(d.models) == 2},
			{"python", pkg + "/adapters/gateways/sqlite_event_store.py", [][2]string{{"if actual != expected_version:", "if False:"}}, "race", d.races && len(d.models) == 2},
			// a save without the position check
			{"typescript", "ts/dist/adapters/gateways/sqlite_read_model_store.js", [][2]string{{"if (stored !== expectedPosition)", "if (false)"}}, "kit:readModelStore.billing.conditionalSave", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_read_model_store.py", [][2]string{{"!= expected_position:", "!= expected_position and False:"}}, "kit:readModelStore.billing.conditionalSave", d.mutate},
			// a command id that is not recorded
			{"typescript", "ts/dist/adapters/gateways/sqlite_event_store.js", [][2]string{{"commandId ?? null", "null"}}, "kit:eventStore.commandIds", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_event_store.py", [][2]string{{"(aggregate_id, expected_version, len(events), command_id),", "(aggregate_id, expected_version, len(events), None),"}}, "kit:eventStore.commandIds", d.mutate},
			// ADR-0067: a refusal that is not recorded
			{"typescript", "ts/dist/adapters/gateways/sqlite_event_store.js", [][2]string{{`"INSERT INTO domainc_refusals (aggregate_id, command_id) VALUES (?, ?)"`, `"INSERT INTO domainc_refusals (aggregate_id, command_id) SELECT ?, ? WHERE 0"`}}, "kit:eventStore.refusals", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_event_store.py", [][2]string{{`"INSERT INTO domainc_refusals (aggregate_id, command_id) VALUES (?, ?)"`, `"INSERT INTO domainc_refusals (aggregate_id, command_id) SELECT ?, ? WHERE 0"`}}, "kit:eventStore.refusals", d.mutate},
			// ADR-0067 stage 3c: a saga id that is not recorded
			{"typescript", "ts/dist/adapters/gateways/sqlite_event_store.js", [][2]string{{`"INSERT INTO domainc_saga_appends (sequence, saga_id) VALUES (?, ?)"`, `"INSERT INTO domainc_saga_appends (sequence, saga_id) SELECT ?, ? WHERE 0"`}}, "kit:eventStore.sagaIds", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_event_store.py", [][2]string{{`"INSERT INTO domainc_saga_appends (sequence, saga_id) VALUES (?, ?)"`, `"INSERT INTO domainc_saga_appends (sequence, saga_id) SELECT ?, ? WHERE 0"`}}, "kit:eventStore.sagaIds", d.mutate},
			// ADR-0058: a discard that deletes nothing leaves the damage for the rebuild to start from
			{"typescript", "ts/dist/adapters/gateways/sqlite_read_model_store.js", [][2]string{{`"DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ?"`, `"DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ? AND 0"`}}, "kit:readModelStore.billing.discard", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_read_model_store.py", [][2]string{{`"DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ?"`, `"DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ? AND 0"`}}, "kit:readModelStore.billing.discard", d.mutate},
			{"typescript", "ts/dist/adapters/gateways/sqlite_read_model_store.js", [][2]string{{`"DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ?"`, `"DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ? AND 0"`}}, "rebuild", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_read_model_store.py", [][2]string{{`"DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ?"`, `"DELETE FROM domainc_read_models WHERE name = ? AND aggregate_id = ? AND 0"`}}, "rebuild", d.mutate},
			// ADR-0059: a save that does not compare the generation stores what was read before a rebuild
			{"typescript", "ts/dist/adapters/gateways/sqlite_read_model_store.js", [][2]string{{`!== expectedGeneration)`, `!== expectedGeneration && false)`}}, "kit:readModelStore.billing.generation", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_read_model_store.py", [][2]string{{"!= expected_generation:", "!= expected_generation and False:"}}, "kit:readModelStore.billing.generation", d.mutate},
			{"typescript", "ts/dist/adapters/gateways/sqlite_read_model_store.js", [][2]string{{`!== expectedGeneration)`, `!== expectedGeneration && false)`}}, "stale", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_read_model_store.py", [][2]string{{"!= expected_generation:", "!= expected_generation and False:"}}, "stale", d.mutate},
			// ... and so does a discard that starts no generation
			{"typescript", "ts/dist/adapters/gateways/sqlite_read_model_store.js", [][2]string{{`DO UPDATE SET generation = generation + 1`, `DO UPDATE SET generation = generation`}, {`VALUES (?, ?, 1)`, `VALUES (?, ?, 0)`}}, "kit:readModelStore.billing.generation", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_read_model_store.py", [][2]string{{`DO UPDATE SET generation = generation + 1`, `DO UPDATE SET generation = generation`}, {`VALUES (?, ?, 1)`, `VALUES (?, ?, 0)`}}, "kit:readModelStore.billing.generation", d.mutate},
			{"typescript", "ts/dist/adapters/gateways/sqlite_read_model_store.js", [][2]string{{`DO UPDATE SET generation = generation + 1`, `DO UPDATE SET generation = generation`}, {`VALUES (?, ?, 1)`, `VALUES (?, ?, 0)`}}, "stale", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_read_model_store.py", [][2]string{{`DO UPDATE SET generation = generation + 1`, `DO UPDATE SET generation = generation`}, {`VALUES (?, ?, 1)`, `VALUES (?, ?, 0)`}}, "stale", d.mutate},
			// ... and a discard whose two writes are not one transaction: a process that
			// stops between them leaves the read model removed in its old generation
			{"typescript", "ts/dist/adapters/gateways/sqlite_read_model_store.js", [][2]string{{"\n        (0, sqlite_js_1.transaction)(this.db, () => {", "\n        ((_db, body) => body())(this.db, () => {"}}, "crash-rebuild", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite_read_model_store.py", [][2]string{{"\n        transaction(self._connection, body)", "\n        body()"}}, "crash-rebuild", d.mutate},
			// writes that are not one transaction: a process that stops between them leaves a part
			{"typescript", "ts/dist/adapters/gateways/sqlite.js", [][2]string{{`db.exec("BEGIN IMMEDIATE")`, `db.exec("SELECT 1")`}, {`db.exec("COMMIT")`, `db.exec("SELECT 1")`}, {`db.exec("ROLLBACK")`, `db.exec("SELECT 1")`}}, "crash", d.mutate},
			{"python", pkg + "/adapters/gateways/sqlite.py", [][2]string{{`connection.execute("BEGIN IMMEDIATE")`, `connection.execute("SELECT 1")`}, {`connection.execute("COMMIT")`, `connection.execute("SELECT 1")`}, {`connection.execute("ROLLBACK")`, `connection.execute("SELECT 1")`}}, "crash", d.mutate},
		} {
			// the mutations killed processes detect, or the others
			if crashes := mu.by == "crash" || mu.by == "crash-rebuild"; crashes && !has(part.crashMutations, mu.lang) || !crashes && !part.kit {
				continue
			}
			if !mu.on {
				continue
			}
			p := filepath.Join(ws, filepath.FromSlash(mu.file))
			orig, _ := os.ReadFile(p)
			mutated := orig
			for _, e := range mu.edits {
				next := bytes.Replace(mutated, []byte(e[0]), []byte(e[1]), 1)
				if bytes.Equal(next, mutated) {
					t.Fatalf("mutation of %s did not apply (%q not found)", mu.file, e[0])
				}
				mutated = next
			}
			os.WriteFile(p, mutated, 0o644)
			detected := false
			if check, ok := strings.CutPrefix(mu.by, "kit:"); ok {
				r := kit[mu.lang]()
				detected = !r.Ok && r.Checks[check] == "failed"
			} else if check, ok := strings.CutPrefix(mu.by, "fingerprints:"); ok {
				// the kit's check alone (the whole kit takes long: ADR-0060)
				r := kitOnly[mu.lang]("fingerprints")
				detected = !r.Ok && r.Checks[check] == "failed"
			} else if check, ok := strings.CutPrefix(mu.by, "legacy:"); ok {
				r := kitOnly[mu.lang]("legacy")
				detected = !r.Ok && r.Checks[check] == "failed"
			} else {
				r := processes(mu.lang, mu.by)
				// (a harness that stops on an exception of the gateways prints nothing: also not ok)
				detected = !r.Ok
			}
			os.WriteFile(p, orig, 0o644)
			if !detected {
				t.Errorf("%s: %v was not detected by %s", mu.file, mu.edits, mu.by)
			}
		}
		if part.kit || has(part.crashMutations, "python") {
			clean()
			if r := kit["python"](); !r.Ok {
				t.Errorf("python after restoring the sources: %+v", r)
			}
		}
	}
}
