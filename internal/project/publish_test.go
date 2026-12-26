package project

import (
	"errors"
	"os"
	"path/filepath"
	"testing"

	"github.com/yukiharada1228/domainc/internal/protocol"
)

func TestValidateRelPath(t *testing.T) {
	good := []string{"order.ts", "sub/order.ts"}
	bad := []string{"", "/abs", "../x", "a/../b", "./a", "a//b", "a\\b", ManifestName, "a/"}
	for _, p := range good {
		if err := ValidateRelPath(p); err != nil {
			t.Errorf("%q: %v", p, err)
		}
	}
	for _, p := range bad {
		if err := ValidateRelPath(p); !errors.Is(err, ErrPath) {
			t.Errorf("%q: expected ErrPath, got %v", p, err)
		}
	}
}

func TestValidateOutDirSymlink(t *testing.T) {
	base := t.TempDir()
	if err := os.Symlink(t.TempDir(), filepath.Join(base, "link")); err != nil {
		t.Fatal(err)
	}
	if _, err := ValidateOutDir(base, "link/gen"); !errors.Is(err, ErrPath) {
		t.Fatalf("got %v", err)
	}
	if _, err := ValidateOutDir(base, "gen"); err != nil {
		t.Fatal(err)
	}
}

func stage(t *testing.T, files map[string]string) string {
	d := t.TempDir()
	for p, c := range files {
		os.MkdirAll(filepath.Dir(filepath.Join(d, p)), 0o755)
		if err := os.WriteFile(filepath.Join(d, p), []byte(c), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return d
}

func TestInspectStaging(t *testing.T) {
	d := stage(t, map[string]string{"a.ts": "x"})
	arts, err := InspectStaging(d, []protocol.Artifact{{Path: "a.ts"}}, false)
	if err != nil || arts[0].SHA256 != "2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881" {
		t.Fatalf("%v %+v", err, arts)
	}
	if _, err := InspectStaging(stage(t, map[string]string{"a.ts": "x", "b.ts": "y"}), []protocol.Artifact{{Path: "a.ts"}}, false); !errors.Is(err, ErrPath) {
		t.Errorf("extra file: %v", err)
	}
	if _, err := InspectStaging(stage(t, nil), []protocol.Artifact{{Path: "a.ts"}}, false); !errors.Is(err, ErrPath) {
		t.Errorf("missing file: %v", err)
	}
	if _, err := InspectStaging(d, []protocol.Artifact{{Path: "a.ts"}, {Path: "a.ts"}}, false); !errors.Is(err, ErrPath) {
		t.Errorf("duplicate: %v", err)
	}
	ls := t.TempDir()
	os.Symlink("/etc/hosts", filepath.Join(ls, "a.ts"))
	if _, err := InspectStaging(ls, []protocol.Artifact{{Path: "a.ts"}}, false); !errors.Is(err, ErrPath) {
		t.Errorf("symlink: %v", err)
	}
}

func TestPublishRefusesHandwritten(t *testing.T) {
	out := t.TempDir()
	os.WriteFile(filepath.Join(out, "a.ts"), []byte("handwritten"), 0o644)
	st := stage(t, map[string]string{"a.ts": "gen"})
	arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}}, false)
	err := Publish(st, out, Manifest{Artifacts: arts})
	if !errors.Is(err, ErrWouldOverwrite) {
		t.Fatalf("got %v", err)
	}
	if b, _ := os.ReadFile(filepath.Join(out, "a.ts")); string(b) != "handwritten" {
		t.Fatal("handwritten file modified")
	}
}

func TestPublishOverwritesOwned(t *testing.T) {
	out := t.TempDir()
	for _, content := range []string{"v1", "v2"} {
		st := stage(t, map[string]string{"a.ts": content})
		arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}}, false)
		if err := Publish(st, out, Manifest{Artifacts: arts}); err != nil {
			t.Fatal(err)
		}
	}
	if b, _ := os.ReadFile(filepath.Join(out, "a.ts")); string(b) != "v2" {
		t.Fatalf("got %q", b)
	}
}

func TestPublishRefusesSymlinkTarget(t *testing.T) {
	out := t.TempDir()
	os.Symlink("/etc/hosts", filepath.Join(out, "a.ts"))
	st := stage(t, map[string]string{"a.ts": "gen"})
	arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}}, false)
	if err := Publish(st, out, Manifest{Artifacts: arts}); !errors.Is(err, ErrPath) {
		t.Fatalf("got %v", err)
	}
}

func TestArtifactNamesMustBeFlat(t *testing.T) {
	for _, p := range []string{"sub/a.ts", ".hidden", "a/../b"} {
		if err := ValidateArtifactName(p); !errors.Is(err, ErrPath) {
			t.Errorf("%q: %v", p, err)
		}
	}
}

func TestPublishRollsBackOnFailure(t *testing.T) {
	out := t.TempDir()
	st := stage(t, map[string]string{"a.ts": "v1", "b.ts": "v1"})
	arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}, {Path: "b.ts"}}, false)
	if err := Publish(st, out, Manifest{Entry: "v1", Artifacts: arts}); err != nil {
		t.Fatal(err)
	}
	snap := map[string]string{}
	for _, f := range []string{"a.ts", "b.ts", ManifestName} {
		b, _ := os.ReadFile(filepath.Join(out, f))
		snap[f] = string(b)
	}
	st2 := stage(t, map[string]string{"a.ts": "v2", "b.ts": "v2"})
	arts2, _ := InspectStaging(st2, []protocol.Artifact{{Path: "a.ts"}, {Path: "b.ts"}}, false)
	calls := 0
	publishRename = func(from, to string) error {
		calls++
		if calls == 2 { // fail on the second file, after a.ts was swapped
			return errors.New("injected failure")
		}
		return os.Rename(from, to)
	}
	defer func() { publishRename = os.Rename }()
	if err := Publish(st2, out, Manifest{Entry: "v2", Artifacts: arts2}); err == nil {
		t.Fatal("expected failure")
	}
	for f, want := range snap {
		b, _ := os.ReadFile(filepath.Join(out, f))
		if string(b) != want {
			t.Errorf("%s not restored: %q", f, b)
		}
	}
}

func TestCheckEventSchemas(t *testing.T) {
	out := t.TempDir()
	st := stage(t, map[string]string{"a.ts": "x"})
	arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}}, false)
	v1 := EventSchema{Version: 1, Type: "E", SHA256: "aaa"}
	v2 := EventSchema{Version: 2, Type: "E2", SHA256: "bbb"}
	if err := Publish(st, out, Manifest{Artifacts: arts, EventSchemas: []EventSchema{v1}}); err != nil {
		t.Fatal(err)
	}
	ok := [][]EventSchema{{v1}, {v1, v2}}
	for _, n := range ok {
		if err := CheckEventSchemas(out, n); err != nil {
			t.Errorf("%v: %v", n, err)
		}
	}
	bad := [][]EventSchema{nil, {{Version: 1, Type: "E", SHA256: "zzz"}}, {{Version: 1, Type: "E", SHA256: "zzz"}, v2}}
	for _, n := range bad {
		if err := CheckEventSchemas(out, n); !errors.Is(err, ErrSchemaChange) {
			t.Errorf("%v: expected refusal, got %v", n, err)
		}
	}
}

// stageTree writes files (slash-separated relative paths) into a staging dir.
func stageTree(t *testing.T, files map[string]string) (string, []protocol.Artifact) {
	t.Helper()
	d := t.TempDir()
	var arts []protocol.Artifact
	for n, c := range files {
		p := filepath.Join(d, filepath.FromSlash(n))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(c), 0o644); err != nil {
			t.Fatal(err)
		}
		arts = append(arts, protocol.Artifact{Path: n})
	}
	return d, arts
}

// ADR-0046: subdirectories are accepted only for a layout.
func TestLayoutArtifacts(t *testing.T) {
	for _, p := range []string{"domain/a.ts", "application/usecases/x.py", "main.ts"} {
		if err := ValidateLayoutArtifact(p); err != nil {
			t.Errorf("%q: %v", p, err)
		}
	}
	for _, p := range []string{"a/../b", "/abs", "a/.hidden/b", ".hidden", "a//b", "a/b/c/d/e/f/g", ManifestName} {
		if err := ValidateLayoutArtifact(p); !errors.Is(err, ErrPath) {
			t.Errorf("%q: %v", p, err)
		}
	}
	st, arts := stageTree(t, map[string]string{"domain/a.ts": "x"})
	if _, err := InspectStaging(st, arts, false); !errors.Is(err, ErrPath) {
		t.Errorf("nested artifact accepted without a layout: %v", err)
	}
	if _, err := InspectStaging(st, arts, true); err != nil {
		t.Errorf("layout: %v", err)
	}
	// a manifest without a layout cannot publish into subdirectories
	if err := Publish(st, t.TempDir(), Manifest{Artifacts: arts}); !errors.Is(err, ErrPath) {
		t.Errorf("nested publish without a layout: %v", err)
	}
}

func TestPublishLayout(t *testing.T) {
	out := t.TempDir()
	pub := func(files map[string]string, m Manifest) error {
		t.Helper()
		st, arts := stageTree(t, files)
		arts, err := InspectStaging(st, arts, true)
		if err != nil {
			t.Fatal(err)
		}
		m.Artifacts = arts
		return Publish(st, out, m)
	}
	read := func(n string) string {
		b, err := os.ReadFile(filepath.Join(out, filepath.FromSlash(n)))
		if err != nil {
			return "<missing>"
		}
		return string(b)
	}
	clean := Manifest{Target: "typescript", Arch: "clean"}
	if err := pub(map[string]string{"domain/d.ts": "v1", "application/usecases/a.ts": "a1", "application/usecases/b.ts": "b1", "main.ts": "m1"}, clean); err != nil {
		t.Fatal(err)
	}
	// a hand-written file beside the generated ones is never touched
	os.WriteFile(filepath.Join(out, "application", "usecases", "mine.ts"), []byte("mine"), 0o644)
	// regeneration without use case b: b.ts was generated, so it is removed
	if err := pub(map[string]string{"domain/d.ts": "v2", "application/usecases/a.ts": "a2", "main.ts": "m2"}, clean); err != nil {
		t.Fatal(err)
	}
	for n, want := range map[string]string{"domain/d.ts": "v2", "application/usecases/a.ts": "a2", "application/usecases/b.ts": "<missing>", "application/usecases/mine.ts": "mine", "main.ts": "m2"} {
		if got := read(n); got != want {
			t.Errorf("%s: got %q, want %q", n, got, want)
		}
	}
	// generated files are replaced, hand-written ones refused
	if err := pub(map[string]string{"application/usecases/mine.ts": "gen"}, clean); !errors.Is(err, ErrWouldOverwrite) {
		t.Errorf("hand-written file: %v", err)
	}
	if read("application/usecases/mine.ts") != "mine" || read("domain/d.ts") != "v2" {
		t.Errorf("a refused publish changed the output")
	}
	// another target's manifest: nothing is removed as stale
	if err := pub(map[string]string{"main.py": "p"}, Manifest{Target: "python", Arch: "clean"}); err != nil {
		t.Fatal(err)
	}
	if read("domain/d.ts") != "v2" {
		t.Errorf("files of another target were removed")
	}
}

func TestPublishLayoutRefusesSymlinkDir(t *testing.T) {
	out, elsewhere := t.TempDir(), t.TempDir()
	if err := os.Symlink(elsewhere, filepath.Join(out, "domain")); err != nil {
		t.Skip("symlinks are not available")
	}
	st, arts := stageTree(t, map[string]string{"domain/d.ts": "x"})
	arts, _ = InspectStaging(st, arts, true)
	if err := Publish(st, out, Manifest{Arch: "clean", Artifacts: arts}); !errors.Is(err, ErrPath) {
		t.Fatalf("published through a symlinked directory: %v", err)
	}
	if _, err := os.Stat(filepath.Join(elsewhere, "d.ts")); err == nil {
		t.Fatalf("a file was written outside the output directory")
	}
	// a regular file where a directory is needed
	out2 := t.TempDir()
	os.WriteFile(filepath.Join(out2, "domain"), []byte("file"), 0o644)
	st2, arts2 := stageTree(t, map[string]string{"domain/d.ts": "x"})
	arts2, _ = InspectStaging(st2, arts2, true)
	if err := Publish(st2, out2, Manifest{Arch: "clean", Artifacts: arts2}); !errors.Is(err, ErrPath) {
		t.Fatalf("published under a regular file: %v", err)
	}
}

func TestPublishLayoutRollsBack(t *testing.T) {
	out := t.TempDir()
	clean := Manifest{Target: "typescript", Arch: "clean"}
	st, arts := stageTree(t, map[string]string{"domain/d.ts": "v1", "application/usecases/gone.ts": "g1"})
	arts, _ = InspectStaging(st, arts, true)
	clean.Artifacts = arts
	if err := Publish(st, out, clean); err != nil {
		t.Fatal(err)
	}
	st2, arts2 := stageTree(t, map[string]string{"domain/d.ts": "v2", "adapters/new.ts": "n"})
	arts2, _ = InspectStaging(st2, arts2, true)
	calls := 0
	publishRename = func(from, to string) error {
		calls++
		if calls == 2 {
			return errors.New("injected")
		}
		return os.Rename(from, to)
	}
	defer func() { publishRename = os.Rename }()
	next := Manifest{Target: "typescript", Arch: "clean", Artifacts: arts2}
	if err := Publish(st2, out, next); err == nil {
		t.Fatal("expected the injected failure")
	}
	for n, want := range map[string]string{"domain/d.ts": "v1", "application/usecases/gone.ts": "g1"} {
		b, _ := os.ReadFile(filepath.Join(out, filepath.FromSlash(n)))
		if string(b) != want {
			t.Errorf("%s after rollback: %q", n, b)
		}
	}
	if _, err := os.Stat(filepath.Join(out, "adapters")); err == nil {
		t.Errorf("a directory created by the failed publish was left behind")
	}
}
