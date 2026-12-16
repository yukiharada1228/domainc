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
	arts, err := InspectStaging(d, []protocol.Artifact{{Path: "a.ts"}})
	if err != nil || arts[0].SHA256 != "2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881" {
		t.Fatalf("%v %+v", err, arts)
	}
	if _, err := InspectStaging(stage(t, map[string]string{"a.ts": "x", "b.ts": "y"}), []protocol.Artifact{{Path: "a.ts"}}); !errors.Is(err, ErrPath) {
		t.Errorf("extra file: %v", err)
	}
	if _, err := InspectStaging(stage(t, nil), []protocol.Artifact{{Path: "a.ts"}}); !errors.Is(err, ErrPath) {
		t.Errorf("missing file: %v", err)
	}
	if _, err := InspectStaging(d, []protocol.Artifact{{Path: "a.ts"}, {Path: "a.ts"}}); !errors.Is(err, ErrPath) {
		t.Errorf("duplicate: %v", err)
	}
	ls := t.TempDir()
	os.Symlink("/etc/hosts", filepath.Join(ls, "a.ts"))
	if _, err := InspectStaging(ls, []protocol.Artifact{{Path: "a.ts"}}); !errors.Is(err, ErrPath) {
		t.Errorf("symlink: %v", err)
	}
}

func TestPublishRefusesHandwritten(t *testing.T) {
	out := t.TempDir()
	os.WriteFile(filepath.Join(out, "a.ts"), []byte("handwritten"), 0o644)
	st := stage(t, map[string]string{"a.ts": "gen"})
	arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}})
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
		arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}})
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
	arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}})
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
	arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}, {Path: "b.ts"}})
	if err := Publish(st, out, Manifest{Entry: "v1", Artifacts: arts}); err != nil {
		t.Fatal(err)
	}
	snap := map[string]string{}
	for _, f := range []string{"a.ts", "b.ts", ManifestName} {
		b, _ := os.ReadFile(filepath.Join(out, f))
		snap[f] = string(b)
	}
	st2 := stage(t, map[string]string{"a.ts": "v2", "b.ts": "v2"})
	arts2, _ := InspectStaging(st2, []protocol.Artifact{{Path: "a.ts"}, {Path: "b.ts"}})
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

func TestCheckEventSchema(t *testing.T) {
	out := t.TempDir()
	st := stage(t, map[string]string{"a.ts": "x"})
	arts, _ := InspectStaging(st, []protocol.Artifact{{Path: "a.ts"}})
	v1 := &EventSchema{Version: 1, Type: "E", SHA256: "aaa"}
	if err := Publish(st, out, Manifest{Artifacts: arts, EventSchema: v1}); err != nil {
		t.Fatal(err)
	}
	if err := CheckEventSchema(out, &EventSchema{Version: 1, Type: "E", SHA256: "aaa"}); err != nil {
		t.Errorf("same schema: %v", err)
	}
	if err := CheckEventSchema(out, &EventSchema{Version: 1, Type: "E", SHA256: "bbb"}); !errors.Is(err, ErrSchemaChange) {
		t.Errorf("changed without version: %v", err)
	}
	if err := CheckEventSchema(out, &EventSchema{Version: 2, Type: "E2", SHA256: "bbb"}); err != nil {
		t.Errorf("new version: %v", err)
	}
	if err := CheckEventSchema(out, &EventSchema{Version: 0, Type: "E0", SHA256: "aaa"}); !errors.Is(err, ErrSchemaChange) {
		t.Errorf("downgrade: %v", err)
	}
}
