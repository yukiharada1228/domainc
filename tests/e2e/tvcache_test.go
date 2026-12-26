//go:build e2e

package e2e

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/yukiharada1228/domainc/internal/cli"
	"github.com/yukiharada1228/domainc/internal/toolchain"
)

// TestMain gives the whole e2e run its own, initially empty
// translation-validation cache: the tests never read or write the user's
// cache, and every test package run starts cold (#211).
func TestMain(m *testing.M) {
	dir, err := os.MkdirTemp("", "domainc-e2e-tvcache-")
	if err != nil {
		panic(err)
	}
	os.Setenv("DOMAINC_CACHE_DIR", filepath.Join(dir, "tv"))
	code := m.Run()
	os.RemoveAll(dir)
	os.Exit(code)
}

var tvKeyRe = regexp.MustCompile(`translation validation: (reused from cache|validated \(cache miss|not reached \(cache).*?key ([0-9a-f]{64})`)

// checkTVTimings (#227): what the run reported about the cache must match
// what the worker actually did, read from --timings-json. A hit has the
// re-check (statements, kernel check of the cached proofs, audit) and no
// tactic-proved translation validation of any definition; a miss has the
// per-definition validation and no re-check.
func checkTVTimings(t *testing.T, what, outcome, file string) {
	t.Helper()
	b, err := os.ReadFile(file)
	if err != nil {
		t.Fatalf("%s: timings: %v", what, err)
	}
	var tj struct {
		Timings []struct {
			Name string `json:"name"`
		} `json:"timings"`
	}
	if err := json.Unmarshal(b, &tj); err != nil {
		t.Fatalf("%s: timings: %v", what, err)
	}
	has := func(prefix string) bool {
		for _, e := range tj.Timings {
			if strings.HasPrefix(e.Name, prefix) {
				return true
			}
		}
		return false
	}
	recheck := has("translation validation: cached proofs re-checked") &&
		has("translation validation: re-check: kernel check of the cached proofs") &&
		has("translation validation: re-check: statements") &&
		has("translation validation: re-check: audit")
	searched := has("translation validation: tv ") || has("translation validation: e2e ")
	switch outcome {
	case "reused from cache":
		if !recheck || searched {
			t.Errorf("%s: reported a cache hit, but the worker re-checked=%v and searched proofs=%v\n%s", what, recheck, searched, b)
		}
	case "validated (cache miss":
		if recheck || !searched {
			t.Errorf("%s: reported a cache miss, but the worker re-checked=%v and searched proofs=%v\n%s", what, recheck, searched, b)
		}
	}
}

// TestTVCache (#211, ADR-0043): a cached translation validation is reused
// only for exactly the same inputs; every change of an input, a damaged or
// forged entry, and a spec that fails its gate lead to validation again or
// to refusal, never to a cached success.
func TestTVCache(t *testing.T) {
	root := repoRoot(t)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	cache := filepath.Join(t.TempDir(), "tv")
	t.Setenv("DOMAINC_CACHE_DIR", cache)
	ws := t.TempDir()
	if err := exec.Command("cp", "-R", filepath.Join(root, "tests", "e2e", "testdata", "tv-cache")+"/.", ws).Run(); err != nil {
		t.Fatal(err)
	}
	t.Chdir(ws)
	n := 0
	gen := func(extra ...string) (int, string, string) {
		n++
		out := "gen" + strings.Repeat("x", n)
		var o, e bytes.Buffer
		a := &cli.App{Stdout: &o, Stderr: &e, Locate: toolchain.Locate}
		args := append([]string{"generate", "--entry", "Tally", "--backend", "verified", "--out", out,
			"--timings-json", out + ".timings.json"}, extra...)
		code := a.Run(context.Background(), args)
		return code, o.String() + e.String(), out
	}
	outcome := func(log string) (string, string) {
		m := tvKeyRe.FindStringSubmatch(log)
		if m == nil {
			return "", ""
		}
		return m[1], m[2]
	}
	expect := func(what string, wantCode int, wantOutcome string) (string, string, string) {
		t.Helper()
		code, log, out := gen()
		got, key := outcome(log)
		if (wantCode == 0) != (code == 0) || got != wantOutcome {
			t.Fatalf("%s: exit %d, cache outcome %q (want ok=%v, %q)\n%s", what, code, got, wantCode == 0, wantOutcome, log)
		}
		if code == 0 {
			checkTVTimings(t, what, got, out+".timings.json")
		}
		return key, out, log
	}
	edit := func(p, old, new string) func() {
		t.Helper()
		b, err := os.ReadFile(p)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(b), old) {
			t.Fatalf("%s: %q not found", p, old)
		}
		if err := os.WriteFile(p, []byte(strings.Replace(string(b), old, new, 1)), 0o644); err != nil {
			t.Fatal(err)
		}
		return func() { os.WriteFile(p, b, 0o644) }
	}
	const miss, hit, notReached = "validated (cache miss", "reused from cache", "not reached (cache"

	// cold, then warm: the warm run is byte-for-byte the same publication
	key0, out1, _ := expect("cold", 0, miss)
	key1, out2, _ := expect("warm", 0, hit)
	if key0 != key1 {
		t.Fatalf("same inputs, different keys %s %s", key0, key1)
	}
	for _, f := range []string{"domainc-manifest.json", "tally.ts"} {
		a, _ := os.ReadFile(filepath.Join(out1, f))
		b, _ := os.ReadFile(filepath.Join(out2, f))
		if len(a) == 0 || !bytes.Equal(a, b) {
			t.Errorf("%s differs between the validated and the cached run", f)
		}
	}
	if ents, _ := os.ReadDir(cache); len(ents) != 2 {
		t.Fatalf("want exactly one cache entry (.json and .proofs), got %d files", len(ents))
	}
	if fi, err := os.Stat(cache); err != nil || fi.Mode().Perm() != 0o700 {
		t.Errorf("cache dir mode: %v %v", fi, err)
	}

	// --no-cache validates again and does not consult the cache
	if code, log, _ := gen("--no-cache"); code != 0 || strings.Contains(log, hit) || strings.Contains(log, "cache key") {
		t.Errorf("--no-cache: exit %d\n%s", code, log)
	}
	// the default backend has no translation validation to cache
	if code, log, _ := gen("--backend", "default"); code != 0 || strings.Contains(log, "cache") {
		t.Errorf("--backend default: exit %d\n%s", code, log)
	}

	// every input change is a miss (a new key); restoring it hits again
	for _, c := range []struct{ what, file, old, new string }{
		{"one character of the entry's source", "spec/Tally.lean", "the entry whose", "the entry whose!"},
		{"the imported domain's source", "spec/Limits.lean", "a domain imported", "a domain  imported"},
		{"domainc.toml", "domainc.toml", "Tally imports Limits.", "Tally imports Limits"},
	} {
		undo := edit(c.file, c.old, c.new)
		k, _, _ := expect(c.what, 0, miss)
		if k == key0 {
			t.Errorf("%s: the key did not change", c.what)
		}
		undo()
		expect(c.what+" (restored)", 0, hit)
	}
	// without the trust opt-in nothing runs, cache or not
	undo := edit("domainc.toml", "run_project_lean = true", "run_project_lean = false")
	if code, log, _ := gen(); code == 0 || !strings.Contains(log, "E_PROJECT_LEAN_NOT_TRUSTED") || strings.Contains(log, hit) {
		t.Errorf("untrusted: exit %d\n%s", code, log)
	}
	undo()

	entry := filepath.Join(cache, key0+".json")
	good, err := os.ReadFile(entry)
	if err != nil {
		t.Fatal(err)
	}
	// a damaged entry is not used: warning, validation again, entry rewritten
	if err := os.WriteFile(entry, good[:len(good)/2], 0o600); err != nil {
		t.Fatal(err)
	}
	_, _, log := expect("truncated entry", 0, miss)
	if !strings.Contains(log, "cache entry not used") {
		t.Errorf("truncated entry: no warning\n%s", log)
	}
	expect("rewritten entry", 0, hit)
	// an edited source whose checksum no longer matches
	var e struct {
		Format       int    `json:"format"`
		Key          string `json:"key"`
		Source       string `json:"source"`
		SourceSHA256 string `json:"sourceSha256"`
		ProofsSHA256 string `json:"proofsSha256"`
	}
	if err := json.Unmarshal(good, &e); err != nil {
		t.Fatal(err)
	}
	write := func(v any) {
		b, _ := json.Marshal(v)
		if err := os.WriteFile(entry, b, 0o600); err != nil {
			t.Fatal(err)
		}
	}
	tampered := e
	tampered.Source = strings.Replace(e.Source, "theorem", "theorem ", 1)
	write(tampered)
	if _, _, log := expect("checksum mismatch", 0, miss); !strings.Contains(log, "fails its checksum") {
		t.Errorf("checksum mismatch: no warning\n%s", log)
	}
	// a forged entry with a consistent checksum but a different validation
	// source: the worker compares the text and validates again
	sum := sha256.Sum256([]byte(tampered.Source))
	tampered.SourceSHA256 = hex.EncodeToString(sum[:])
	write(tampered)
	expect("forged source", 0, miss)
	// an entry stored under another key is not used
	other := e
	other.Key = strings.Repeat("0", 64)
	write(other)
	if _, _, log := expect("foreign entry", 0, miss); !strings.Contains(log, "does not belong") {
		t.Errorf("foreign entry: no warning\n%s", log)
	}
	expect("restored entry", 0, hit)
	// proof terms that are not valid (here: not a proof file at all) with a
	// matching checksum: the worker's re-check fails, it validates again
	proofsPath := filepath.Join(cache, key0+".proofs")
	goodProofs, err := os.ReadFile(proofsPath)
	if err != nil {
		t.Fatal(err)
	}
	junk := []byte("not a proof file")
	js := sha256.Sum256(junk)
	if err := os.WriteFile(proofsPath, junk, 0o600); err != nil {
		t.Fatal(err)
	}
	forged := e
	forged.ProofsSHA256 = hex.EncodeToString(js[:])
	write(forged)
	if _, _, log := expect("invalid proofs", 0, miss); !strings.Contains(log, "cached proofs not used") {
		t.Errorf("invalid proofs: no warning\n%s", log)
	}
	expect("rewritten proofs", 0, hit)
	// a group-writable cache directory is not trusted
	if err := os.Chmod(cache, 0o770); err != nil {
		t.Fatal(err)
	}
	if _, _, log := expect("group-writable dir", 0, miss); !strings.Contains(log, "writable by group or others") {
		t.Errorf("group-writable dir: no warning\n%s", log)
	}
	os.Chmod(cache, 0o700)

	// a spec with `sorry` fails even when an entry with the validation source
	// of the proved spec is planted under its key: the gate runs every time
	undo = edit("spec/Tally.lean", "· subst hd; simp [decider, DataDecider.evolveAll, evolve]", "· sorry")
	sk, _, _ := expect("sorry", 1, notReached)
	planted := e
	planted.Key = sk
	b, _ := json.Marshal(planted)
	if err := os.WriteFile(filepath.Join(cache, sk+".proofs"), goodProofs, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(cache, sk+".json"), b, 0o600); err != nil {
		t.Fatal(err)
	}
	code, log, out := gen()
	if code == 0 || strings.Contains(log, hit) || !strings.Contains(log, "sorryAx") {
		t.Errorf("sorry with a planted entry: exit %d\n%s", code, log)
	}
	if _, err := os.Stat(filepath.Join(out, "domainc-manifest.json")); err == nil {
		t.Errorf("sorry: a manifest was written")
	}
	undo()

	// `domainc cache clean` removes the entries and nothing else
	if err := os.WriteFile(filepath.Join(cache, "keep.txt"), []byte("not an entry"), 0o600); err != nil {
		t.Fatal(err)
	}
	var o, eb bytes.Buffer
	if code := (&cli.App{Stdout: &o, Stderr: &eb, Locate: toolchain.Locate}).Run(context.Background(), []string{"cache", "clean"}); code != 0 {
		t.Fatalf("cache clean: %d %s", code, eb.String())
	}
	ents, _ := os.ReadDir(cache)
	if len(ents) != 1 || ents[0].Name() != "keep.txt" {
		t.Errorf("cache clean left %v", ents)
	}
	expect("after clean", 0, miss)
}
