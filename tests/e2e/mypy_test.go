//go:build e2e

package e2e

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The generated Python layers (`generate --arch clean --target python`) pass
// `mypy --strict`, for the oldest Python they support (3.9, ADR-0046) and for
// the Python running the test. The domains are every one whose Python layer
// the other e2e tests generate (TestCleanArchitecture, TestRuntimeConformance,
// TestSqliteAdapters, TestTwoLanguagesOneSqliteFile).
//
// mypy is the one in DOMAINC_MYPY. scripts/check.sh sets it to the mypy on
// PATH and says so; without one it says the check is skipped, and this test
// passes without checking. CI installs a pinned mypy and sets DOMAINC_MYPY,
// so there the check always runs (a DOMAINC_MYPY that does not run fails).
//
// The check is shown to work on each run: a layer with an unannotated
// function (an error under --strict only) and a wrong assignment added to it
// must be refused, for those two reasons.
func TestPythonLayersStrictTypes(t *testing.T) {
	mypy := os.Getenv("DOMAINC_MYPY")
	if mypy == "" {
		t.Log("DOMAINC_MYPY is not set: mypy --strict on the generated Python layers is skipped")
		return
	}
	root := repoRoot(t)
	shapes := filepath.Join("tests", "e2e", "testdata", "cleanarch-shapes")
	version, err := exec.Command(mypy, "--version").CombinedOutput()
	if err != nil {
		t.Fatalf("DOMAINC_MYPY=%s does not run: %v\n%s", mypy, err, version)
	}
	t.Logf("%s", strings.TrimSpace(string(version)))
	cache := t.TempDir()
	check := func(dir, pkg, python string) (string, error) {
		args := []string{"--strict", "--cache-dir", cache, "-p", pkg}
		if python != "" {
			args = append([]string{"--python-version", python}, args...)
		}
		cmd := exec.Command(mypy, args...)
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	for _, d := range []struct {
		name    string
		entry   []string
		project string
	}{
		{"subscription", []string{"--entry", "Domain.Subscription"}, ""},
		{"approval", nil, filepath.Join("examples", "approval")},
		{"tricky", []string{"--entry", "Tricky"}, shapes},
		{"toggle", []string{"--entry", "Toggle"}, shapes},
		{"meter", []string{"--entry", "Meter"}, shapes},
		// ADR-0067 stage 3b: the layers that drive a saga
		{"fulfillment", []string{"--entry", "Domain.Fulfillment"}, ""},
		// stage 4: a saga over two participants
		{"checkout", []string{"--entry", "Domain.Checkout"}, ""},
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
		args := append([]string{"generate", "--arch", "clean", "--target", "python", "--out", pkg}, d.entry...)
		if code, msg := runCLIHere(t, args...); code != 0 {
			t.Fatalf("%s: %d\n%s", d.name, code, msg)
		}
		for _, python := range []string{"3.9", ""} {
			if out, err := check(ws, pkg, python); err != nil || !strings.Contains(out, "Success: no issues found") {
				t.Errorf("%s: mypy --strict (python %q): %v\n%s", d.name, python, err, out)
			}
		}
		if d.name != "subscription" {
			continue
		}
		// the check refuses a layer with type errors, for those errors
		main := filepath.Join(ws, pkg, "main.py")
		src, err := os.ReadFile(main)
		if err != nil {
			t.Fatal(err)
		}
		bad := string(src) + "\n\ndef _domainc_unannotated(x):\n    return x\n\n\n_domainc_wrong: int = \"not an int\"\n"
		if err := os.WriteFile(main, []byte(bad), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := check(ws, pkg, "")
		if err == nil {
			t.Errorf("mypy --strict accepted a layer with type errors:\n%s", out)
		}
		for _, want := range []string{"Function is missing a type annotation", "Incompatible types in assignment"} {
			if !strings.Contains(out, want) {
				t.Errorf("mypy --strict on a layer with type errors does not report %q:\n%s", want, out)
			}
		}
	}
}

// The single-module Python output (`generate --target python`, ADR-0046)
// passes `mypy --strict` for Python 3.9 and for the running Python: every
// entry TestPythonIRBackend generates (pythonIREntries), and the module of
// every IR construct the coverage self-test writes (irts-selftest). The mypy
// is the one TestPythonLayersStrictTypes uses (DOMAINC_MYPY; without it this
// test passes without checking, and scripts/check.sh says so). A module with
// an unannotated function and a wrong assignment added must be refused, for
// those two reasons.
func TestPythonModulesStrictTypes(t *testing.T) {
	mypy := os.Getenv("DOMAINC_MYPY")
	if mypy == "" {
		t.Log("DOMAINC_MYPY is not set: mypy --strict on the generated Python modules is skipped")
		return
	}
	root := repoRoot(t)
	cache := t.TempDir()
	check := func(dir, file, python string) (string, error) {
		args := []string{"--strict", "--cache-dir", cache, file}
		if python != "" {
			args = append([]string{"--python-version", python}, args...)
		}
		cmd := exec.Command(mypy, args...)
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	both := func(what, dir, file string) {
		for _, python := range []string{"3.9", ""} {
			if out, err := check(dir, file, python); err != nil || !strings.Contains(out, "Success: no issues found") {
				t.Errorf("%s: mypy --strict (python %q): %v\n%s", what, python, err, out)
			}
		}
	}
	for _, en := range pythonIREntries {
		worker := ""
		if strings.HasPrefix(en.entry, "Test.") {
			worker = "domainc-worker-test"
		}
		t.Setenv("DOMAINC_WORKER_NAME", worker)
		ws := t.TempDir()
		t.Chdir(ws)
		t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
		if code, msg := runCLIHere(t, "generate", "--entry", en.entry, "--target", "python", "--out", "gen"); code != 0 {
			t.Fatalf("%s: %d\n%s", en.entry, code, msg)
		}
		gen := filepath.Join(ws, "gen")
		both(en.entry, gen, en.stem+".py")
		if en.entry != "Domain.Account" {
			continue
		}
		// the check refuses a module with type errors, for those errors
		src, err := os.ReadFile(filepath.Join(gen, en.stem+".py"))
		if err != nil {
			t.Fatal(err)
		}
		bad := string(src) + "\n\ndef _domainc_unannotated(x):\n    return x\n\n\n_domainc_wrong: int = \"not an int\"\n"
		if err := os.WriteFile(filepath.Join(gen, "bad.py"), []byte(bad), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := check(gen, "bad.py", "")
		if err == nil {
			t.Errorf("mypy --strict accepted a module with type errors:\n%s", out)
		}
		for _, want := range []string{"Function is missing a type annotation", "Incompatible types in assignment"} {
			if !strings.Contains(out, want) {
				t.Errorf("mypy --strict on a module with type errors does not report %q:\n%s", want, out)
			}
		}
	}
	// every IR construct (the module TestPythonIRBackend runs the coverage cases on)
	t.Setenv("DOMAINC_WORKER_NAME", "")
	ws := t.TempDir()
	run(t, ws, filepath.Join(root, "compiler", ".lake", "build", "bin", "irts-selftest"), filepath.Join(ws, "gen"))
	both("IR coverage module", filepath.Join(ws, "gen", "pycover"), "cover.py")
}
