package tvcache

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func write(t *testing.T, p, s string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(p, []byte(s), 0o644); err != nil {
		t.Fatal(err)
	}
}

func fixture(t *testing.T) (Inputs, string) {
	d := t.TempDir()
	write(t, filepath.Join(d, "domainc"), "cli")
	write(t, filepath.Join(d, "worker"), "worker")
	write(t, filepath.Join(d, "lib", "DomainC", "Audit.olean"), "allowed axioms v1")
	write(t, filepath.Join(d, "lib", "DomainC", "Core.olean"), "core")
	write(t, filepath.Join(d, "lib", "DomainC", "notes.txt"), "ignored")
	write(t, filepath.Join(d, "spec", "A.lean"), "def a := 1")
	write(t, filepath.Join(d, "spec", "B.lean"), "import A\ndef b := A.a")
	return Inputs{
		ProtocolVersion: 1,
		DomaincExe:      filepath.Join(d, "domainc"),
		Worker:          filepath.Join(d, "worker"),
		CompilerLib:     filepath.Join(d, "lib"),
		LeanPin:         "leanprover/lean4:v4.24.0",
		LeanVersion:     "Lean (version 4.24.0)",
		Config:          []byte("[trust]\nrun_project_lean = true\n"),
		Sources:         []File{{"spec/A.lean", filepath.Join(d, "spec", "A.lean")}, {"spec/B.lean", filepath.Join(d, "spec", "B.lean")}},
		Params:          map[string]any{"entry": "B", "target": "typescript", "backend": "verified", "graphErrors": false},
	}, d
}

// proofsFile writes worker-style proof terms (any bytes) to a temp file.
func proofsFile(t *testing.T, content string) string {
	t.Helper()
	p := filepath.Join(t.TempDir(), "proofs")
	write(t, p, content)
	return p
}

func mustKey(t *testing.T, in Inputs) string {
	t.Helper()
	k, err := Key(in)
	if err != nil {
		t.Fatal(err)
	}
	return k
}

// Every input of a validation result is part of the key (#211).
func TestKeyCoversEveryInput(t *testing.T) {
	in, d := fixture(t)
	base := mustKey(t, in)
	if mustKey(t, in) != base {
		t.Fatal("key is not deterministic")
	}
	cases := []struct {
		name   string
		change func(in *Inputs)
	}{
		{"one character of a source", func(*Inputs) { write(t, filepath.Join(d, "spec", "B.lean"), "import A\ndef b := A.a ") }},
		{"an imported source", func(*Inputs) { write(t, filepath.Join(d, "spec", "A.lean"), "def a := 2") }},
		{"the domainc binary", func(*Inputs) { write(t, filepath.Join(d, "domainc"), "cli2") }},
		{"the worker binary", func(*Inputs) { write(t, filepath.Join(d, "worker"), "worker2") }},
		{"a compiler .olean (e.g. the axiom allow-list)", func(*Inputs) { write(t, filepath.Join(d, "lib", "DomainC", "Audit.olean"), "allowed axioms v2") }},
		{"a new compiler .olean", func(*Inputs) { write(t, filepath.Join(d, "lib", "DomainC", "Extra.olean"), "x") }},
		{"a renamed compiler .olean", func(*Inputs) {
			os.Rename(filepath.Join(d, "lib", "DomainC", "Core.olean"), filepath.Join(d, "lib", "DomainC", "Core2.olean"))
		}},
		{"the toolchain pin", func(in *Inputs) { in.LeanPin = "leanprover/lean4:v4.25.0" }},
		{"the lean version", func(in *Inputs) { in.LeanVersion = "Lean (version 4.24.1)" }},
		{"the trust setting", func(in *Inputs) { in.Config = []byte("[trust]\nrun_project_lean = false\n") }},
		{"a comment in domainc.toml", func(in *Inputs) { in.Config = append(in.Config, "# x\n"...) }},
		{"the backend", func(in *Inputs) { in.Params["backend"] = "default" }},
		{"the entry", func(in *Inputs) { in.Params["entry"] = "A" }},
		{"the graph flag", func(in *Inputs) { in.Params["graphErrors"] = true }},
		{"the protocol version", func(in *Inputs) { in.ProtocolVersion = 2 }},
		{"a source's name", func(in *Inputs) { in.Sources[0].Name = "spec/A2.lean" }},
		{"the source order", func(in *Inputs) { in.Sources[0], in.Sources[1] = in.Sources[1], in.Sources[0] }},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			in, d2 := fixture(t)
			d = d2
			c.change(&in)
			if k := mustKey(t, in); k == base || k == "" {
				t.Errorf("key unchanged after changing %s", c.name)
			}
		})
	}
	// files that are not .olean do not matter
	in2, d2 := fixture(t)
	write(t, filepath.Join(d2, "lib", "DomainC", "notes.txt"), "changed")
	if mustKey(t, in2) != base {
		t.Error("a non-.olean file changed the key")
	}
}

func TestKeyFailsOnMissingInputs(t *testing.T) {
	for _, f := range []func(in *Inputs){
		func(in *Inputs) { in.Worker = "/nonexistent/worker" },
		func(in *Inputs) { in.Sources[1].Path = "/nonexistent/B.lean" },
		func(in *Inputs) { in.CompilerLib = t.TempDir() }, // no .olean at all
	} {
		in, _ := fixture(t)
		f(&in)
		if _, err := Key(in); err == nil {
			t.Error("missing input accepted")
		}
	}
}

func TestStoreLookup(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "tv")
	key := strings.Repeat("ab", 32)
	if _, _, found, err := Lookup(dir, key); found || err != nil {
		t.Fatalf("empty cache: %v %v", found, err)
	}
	if err := Store(dir, key, "theorem tv_0 ...", proofsFile(t, "PROOFS")); err != nil {
		t.Fatal(err)
	}
	src, proofs, found, err := Lookup(dir, key)
	if !found || err != nil || src != "theorem tv_0 ..." || proofs != filepath.Join(dir, key+".proofs") {
		t.Fatalf("lookup: %q %q %v %v", src, proofs, found, err)
	}
	if b, _ := os.ReadFile(proofs); string(b) != "PROOFS" {
		t.Errorf("stored proofs %q", b)
	}
	for _, f := range []string{key + ".json", key + ".proofs"} {
		fi, _ := os.Stat(filepath.Join(dir, f))
		if fi.Mode().Perm() != 0o600 {
			t.Errorf("%s mode %v", f, fi.Mode().Perm())
		}
	}
	other := strings.Repeat("cd", 32)
	if _, _, found, err := Lookup(dir, other); found || err != nil {
		t.Errorf("other key: %v %v", found, err)
	}
	if _, _, _, err := Lookup(dir, "../x"); err == nil {
		t.Error("invalid key accepted")
	}
	if err := Store(dir, key, "", proofsFile(t, "P")); err == nil {
		t.Error("empty source stored")
	}
	if err := Store(dir, key, "S", proofsFile(t, "")); err == nil {
		t.Error("empty proofs stored")
	}
	if err := Store(dir, key, "S", "/nonexistent/proofs"); err == nil {
		t.Error("missing proofs stored")
	}
}

func TestLookupRejectsUntrustedEntries(t *testing.T) {
	key := strings.Repeat("ab", 32)
	setup := func(t *testing.T) (string, string) {
		dir := filepath.Join(t.TempDir(), "tv")
		if err := Store(dir, key, "SOURCE", proofsFile(t, "PROOFS")); err != nil {
			t.Fatal(err)
		}
		return dir, filepath.Join(dir, key+".json")
	}
	for _, c := range []struct {
		name, want string
		mutate     func(t *testing.T, dir, p string)
	}{
		{"truncated", "corrupt", func(t *testing.T, dir, p string) {
			b, _ := os.ReadFile(p)
			os.WriteFile(p, b[:len(b)/2], 0o600)
		}},
		{"edited source", "checksum", func(t *testing.T, dir, p string) {
			b, _ := os.ReadFile(p)
			os.WriteFile(p, []byte(strings.Replace(string(b), "SOURCE", "S0URCE", 1)), 0o600)
		}},
		{"other key", "does not belong", func(t *testing.T, dir, p string) {
			b, _ := os.ReadFile(p)
			os.WriteFile(p, []byte(strings.Replace(string(b), key, strings.Repeat("cd", 32), 1)), 0o600)
		}},
		{"unknown field", "corrupt", func(t *testing.T, dir, p string) {
			b, _ := os.ReadFile(p)
			os.WriteFile(p, []byte(strings.Replace(string(b), "{", `{"extra":1,`, 1)), 0o600)
		}},
		{"symlinked entry", "not a regular file", func(t *testing.T, dir, p string) {
			alt := filepath.Join(t.TempDir(), "e.json")
			b, _ := os.ReadFile(p)
			os.WriteFile(alt, b, 0o600)
			os.Remove(p)
			os.Symlink(alt, p)
		}},
		{"edited proofs", "fail their checksum", func(t *testing.T, dir, p string) {
			os.WriteFile(strings.TrimSuffix(p, ".json")+".proofs", []byte("PR00FS"), 0o600)
		}},
		{"missing proofs", "proofs of entry", func(t *testing.T, dir, p string) {
			os.Remove(strings.TrimSuffix(p, ".json") + ".proofs")
		}},
		{"symlinked proofs", "not a regular file", func(t *testing.T, dir, p string) {
			pp := strings.TrimSuffix(p, ".json") + ".proofs"
			alt := filepath.Join(t.TempDir(), "p")
			b, _ := os.ReadFile(pp)
			os.WriteFile(alt, b, 0o600)
			os.Remove(pp)
			os.Symlink(alt, pp)
		}},
		{"group-writable dir", "writable by group", func(t *testing.T, dir, p string) { os.Chmod(dir, 0o770) }},
		{"world-writable dir", "writable by group", func(t *testing.T, dir, p string) { os.Chmod(dir, 0o707) }},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir, p := setup(t)
			c.mutate(t, dir, p)
			src, _, found, err := Lookup(dir, key)
			if found || err == nil || !strings.Contains(err.Error(), c.want) {
				t.Errorf("found=%v src=%q err=%v (want error containing %q)", found, src, err, c.want)
			}
		})
	}
	t.Run("symlinked dir", func(t *testing.T) {
		dir, _ := setup(t)
		link := filepath.Join(t.TempDir(), "link")
		os.Symlink(dir, link)
		if _, _, found, err := Lookup(link, key); found || err == nil {
			t.Errorf("symlinked dir trusted: %v %v", found, err)
		}
		if err := Store(link, key, "X", proofsFile(t, "P")); err == nil {
			t.Error("stored through a symlinked dir")
		}
	})
}

func TestCleanRemovesOnlyEntries(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "tv")
	k1, k2 := strings.Repeat("ab", 32), strings.Repeat("cd", 32)
	Store(dir, k1, "A", proofsFile(t, "PA"))
	Store(dir, k2, "B", proofsFile(t, "PB"))
	write(t, filepath.Join(dir, "keep.json"), "{}")
	write(t, filepath.Join(dir, "notes"), "x")
	n, err := Clean(dir)
	if err != nil || n != 2 {
		t.Fatalf("clean: %d %v", n, err)
	}
	ents, _ := os.ReadDir(dir)
	if len(ents) != 2 {
		t.Errorf("clean removed non-entries: %v", ents)
	}
	os.Remove(filepath.Join(dir, "keep.json"))
	os.Remove(filepath.Join(dir, "notes"))
	Store(dir, k1, "A", proofsFile(t, "PA"))
	if n, err := Clean(dir); err != nil || n != 1 {
		t.Fatalf("clean: %d %v", n, err)
	}
	if _, err := os.Stat(dir); !os.IsNotExist(err) {
		t.Error("empty cache dir kept")
	}
	if n, err := Clean(dir); err != nil || n != 0 {
		t.Errorf("clean of a missing dir: %d %v", n, err)
	}
}

func TestDirFromEnv(t *testing.T) {
	t.Setenv("DOMAINC_CACHE_DIR", "rel/tv")
	d, err := Dir()
	if err != nil || !filepath.IsAbs(d) || !strings.HasSuffix(d, filepath.Join("rel", "tv")) {
		t.Errorf("Dir() = %q %v", d, err)
	}
}
