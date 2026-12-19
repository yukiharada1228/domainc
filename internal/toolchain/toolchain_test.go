package toolchain

import (
	"os"
	"path/filepath"
	"testing"
)

// fakeInstall lays out <root>/bin/domainc and <root>/compiler with a worker.
func fakeInstall(t *testing.T, root string) string {
	t.Helper()
	comp := filepath.Join(root, "compiler")
	must(t, os.MkdirAll(filepath.Join(comp, ".lake", "build", "bin"), 0o755))
	must(t, os.WriteFile(filepath.Join(comp, "lean-toolchain"), []byte("leanprover/lean4:v4.24.0\n"), 0o644))
	must(t, os.WriteFile(filepath.Join(comp, ".lake", "build", "bin", "domainc-worker"), nil, 0o755))
	must(t, os.MkdirAll(filepath.Join(root, "bin"), 0o755))
	exe := filepath.Join(root, "bin", "domainc")
	must(t, os.WriteFile(exe, nil, 0o755))
	return exe
}

func must(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func withExe(t *testing.T, exe string) {
	t.Helper()
	old := executable
	executable = func() (string, error) { return exe, nil }
	t.Cleanup(func() { executable = old })
}

func inDir(t *testing.T, dir string) {
	t.Helper()
	old, _ := os.Getwd()
	must(t, os.Chdir(dir))
	t.Cleanup(func() { _ = os.Chdir(old) })
}

func realpath(t *testing.T, p string) string {
	r, err := filepath.EvalSymlinks(p)
	must(t, err)
	return r
}

func TestLocateBesideExecutable(t *testing.T) {
	t.Setenv("DOMAINC_COMPILER_DIR", "")
	t.Setenv("DOMAINC_WORKER_NAME", "")
	inst := t.TempDir()
	exe := fakeInstall(t, inst)
	// Invoked through a symlink elsewhere (e.g. ~/bin/domainc).
	link := filepath.Join(t.TempDir(), "domainc")
	must(t, os.Symlink(exe, link))
	withExe(t, link)
	inDir(t, t.TempDir())
	tc, err := Locate("")
	if err != nil {
		t.Fatal(err)
	}
	if realpath(t, tc.CompilerDir) != realpath(t, filepath.Join(inst, "compiler")) {
		t.Fatalf("CompilerDir = %s", tc.CompilerDir)
	}
}

func TestLocateOrder(t *testing.T) {
	t.Setenv("DOMAINC_WORKER_NAME", "")
	inst := t.TempDir()
	withExe(t, fakeInstall(t, inst))
	work := t.TempDir()
	fakeInstall(t, work) // gives ./compiler
	inDir(t, work)

	t.Setenv("DOMAINC_COMPILER_DIR", "")
	tc, err := Locate("")
	must(t, err)
	if realpath(t, tc.CompilerDir) != realpath(t, filepath.Join(work, "compiler")) {
		t.Fatalf("./compiler should win over the executable: %s", tc.CompilerDir)
	}

	// An explicit but wrong location is an error, never a fallback.
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(work, "nope"))
	if _, err := Locate(""); err == nil {
		t.Fatal("wrong $DOMAINC_COMPILER_DIR must fail")
	}
	if _, err := Locate(filepath.Join(work, "nope")); err == nil {
		t.Fatal("wrong --compiler-dir must fail")
	}
}

func TestLocateNothingNamesConventionalDir(t *testing.T) {
	t.Setenv("DOMAINC_COMPILER_DIR", "")
	withExe(t, filepath.Join(t.TempDir(), "bin", "domainc"))
	inDir(t, t.TempDir())
	if _, err := Locate(""); err == nil {
		t.Fatal("expected not found")
	}
}
