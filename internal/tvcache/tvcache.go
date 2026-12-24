// Package tvcache stores successful translation validations of
// `generate --backend verified` (ADR-0043). An entry records the exact
// validation source the worker elaborated and audited, under a key that
// hashes everything the result depends on. The worker reuses an entry only
// when the source it generates now is exactly the stored text; anything that
// does not match (key, checksum, format, permissions) is ignored with a
// warning and validation runs again.
package tvcache

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

// FormatVersion changes whenever the key or the entry layout changes.
const FormatVersion = 2

// File is one input file of the key (content is hashed, path is recorded).
type File struct {
	Name string // stable label, e.g. a domain source path relative to the project
	Path string // where to read it
}

// Inputs is everything a translation validation result depends on.
type Inputs struct {
	ProtocolVersion int
	DomaincExe      string // the running domainc executable
	Worker          string // the worker executable
	CompilerLib     string // <compiler>/.lake/build/lib/lean (every .olean is hashed)
	LeanPin         string // content of lean-toolchain
	LeanVersion     string // output of `lean --version`
	Config          []byte // domainc.toml, verbatim (nil when absent)
	Sources         []File // project-side domain sources
	Params          map[string]any
}

// Key hashes the inputs. Every component is length-prefixed and labelled so
// that no two different inputs serialise to the same byte stream.
func Key(in Inputs) (string, error) {
	h := sha256.New()
	put := func(label string, b []byte) {
		fmt.Fprintf(h, "%s:%d:", label, len(b))
		h.Write(b)
		h.Write([]byte{'\n'})
	}
	put("format", []byte(fmt.Sprint(FormatVersion)))
	put("protocol", []byte(fmt.Sprint(in.ProtocolVersion)))
	for _, f := range []struct{ label, path string }{{"domainc", in.DomaincExe}, {"worker", in.Worker}} {
		d, err := fileDigest(f.path)
		if err != nil {
			return "", fmt.Errorf("hash %s: %w", f.label, err)
		}
		put(f.label, []byte(d))
	}
	lib, err := treeDigest(in.CompilerLib, ".olean")
	if err != nil {
		return "", fmt.Errorf("hash compiler library: %w", err)
	}
	put("compiler-lib", []byte(lib))
	put("lean-toolchain", []byte(in.LeanPin))
	put("lean-version", []byte(in.LeanVersion))
	put("config", in.Config)
	for _, f := range in.Sources {
		d, err := fileDigest(f.Path)
		if err != nil {
			return "", fmt.Errorf("hash %s: %w", f.Name, err)
		}
		put("source-name", []byte(f.Name))
		put("source", []byte(d))
	}
	params, err := json.Marshal(in.Params) // map keys are sorted
	if err != nil {
		return "", err
	}
	put("params", params)
	return hex.EncodeToString(h.Sum(nil)), nil
}

func fileDigest(p string) (string, error) {
	f, err := os.Open(p)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

// treeDigest hashes the relative path and content of every file with the
// given suffix under root, in sorted order.
func treeDigest(root, suffix string) (string, error) {
	var files []string
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(p, suffix) {
			files = append(files, p)
		}
		return nil
	})
	if err != nil {
		return "", err
	}
	if len(files) == 0 {
		return "", fmt.Errorf("no %s files under %s", suffix, root)
	}
	sort.Strings(files)
	h := sha256.New()
	for _, p := range files {
		rel, _ := filepath.Rel(root, p)
		d, err := fileDigest(p)
		if err != nil {
			return "", err
		}
		fmt.Fprintf(h, "%s\x00%s\n", filepath.ToSlash(rel), d)
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

// Entry is the stored record of one successful validation. The proof terms
// are in <key>.proofs beside it (#217). Neither is trusted: the worker
// elaborates the statements again and has the kernel check the proofs.
type Entry struct {
	Format int    `json:"format"`
	Key    string `json:"key"`
	Source string `json:"source"`
	// SourceSHA256 / ProofsSHA256 detect a truncated or edited entry.
	SourceSHA256 string `json:"sourceSha256"`
	ProofsSHA256 string `json:"proofsSha256"`
}

// Dir resolves the cache directory: $DOMAINC_CACHE_DIR, else
// <user cache dir>/domainc/tv.
func Dir() (string, error) {
	if d := os.Getenv("DOMAINC_CACHE_DIR"); d != "" {
		return filepath.Abs(d)
	}
	base, err := os.UserCacheDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(base, "domainc", "tv"), nil
}

var ErrUnsafeDir = errors.New("cache directory is not private")

// checkDir accepts only a real directory (not a symlink) owned by the
// current user that neither group nor others can write.
func checkDir(dir string) error {
	fi, err := os.Lstat(dir)
	if err != nil {
		return err
	}
	if fi.Mode()&fs.ModeSymlink != 0 || !fi.IsDir() {
		return fmt.Errorf("%w: %s is not a directory", ErrUnsafeDir, dir)
	}
	if fi.Mode().Perm()&0o022 != 0 {
		return fmt.Errorf("%w: %s is writable by group or others (%v)", ErrUnsafeDir, dir, fi.Mode().Perm())
	}
	if !ownedByMe(fi) {
		return fmt.Errorf("%w: %s is owned by another user", ErrUnsafeDir, dir)
	}
	return nil
}

func entryPath(dir, key string) string  { return filepath.Join(dir, key+".json") }
func proofsPath(dir, key string) string { return filepath.Join(dir, key+".proofs") }

func validKey(key string) bool {
	if len(key) != 64 {
		return false
	}
	_, err := hex.DecodeString(key)
	return err == nil
}

// Lookup returns the stored validation source and the path of the stored
// proof terms for key. found=false with a nil error is an ordinary miss; a
// non-nil error explains why an existing entry (or the directory) was not
// used, and the caller validates again.
func Lookup(dir, key string) (source, proofs string, found bool, err error) {
	if !validKey(key) {
		return "", "", false, fmt.Errorf("invalid key %q", key)
	}
	if _, err := os.Lstat(dir); errors.Is(err, fs.ErrNotExist) {
		return "", "", false, nil
	}
	if err := checkDir(dir); err != nil {
		return "", "", false, err
	}
	p := entryPath(dir, key)
	fi, err := os.Lstat(p)
	if errors.Is(err, fs.ErrNotExist) {
		return "", "", false, nil
	}
	if err != nil {
		return "", "", false, err
	}
	if !fi.Mode().IsRegular() {
		return "", "", false, fmt.Errorf("entry %s is not a regular file", p)
	}
	b, err := os.ReadFile(p)
	if err != nil {
		return "", "", false, err
	}
	var e Entry
	dec := json.NewDecoder(strings.NewReader(string(b)))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&e); err != nil {
		return "", "", false, fmt.Errorf("entry %s is corrupt: %v", p, err)
	}
	if e.Format != FormatVersion || e.Key != key {
		return "", "", false, fmt.Errorf("entry %s does not belong to this key or format", p)
	}
	sum := sha256.Sum256([]byte(e.Source))
	if e.Source == "" || hex.EncodeToString(sum[:]) != e.SourceSHA256 {
		return "", "", false, fmt.Errorf("entry %s fails its checksum", p)
	}
	pp := proofsPath(dir, key)
	pfi, err := os.Lstat(pp)
	if err != nil {
		return "", "", false, fmt.Errorf("proofs of entry %s: %v", p, err)
	}
	if !pfi.Mode().IsRegular() {
		return "", "", false, fmt.Errorf("proofs %s are not a regular file", pp)
	}
	if d, err := fileDigest(pp); err != nil || d != e.ProofsSHA256 {
		return "", "", false, fmt.Errorf("proofs %s fail their checksum", pp)
	}
	return e.Source, pp, true, nil
}

// Store records a successful validation: the source and a copy of the proof
// terms written by the worker, each atomically (temp file + rename; the
// proofs first, so an entry never points to missing proofs).
func Store(dir, key, source, proofsFile string) error {
	if !validKey(key) || source == "" {
		return fmt.Errorf("invalid entry")
	}
	proofs, err := os.ReadFile(proofsFile)
	if err != nil || len(proofs) == 0 {
		return fmt.Errorf("no proof terms to store: %v", err)
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return err
	}
	if err := checkDir(dir); err != nil {
		return err
	}
	ps := sha256.Sum256(proofs)
	sum := sha256.Sum256([]byte(source))
	b, err := json.Marshal(Entry{Format: FormatVersion, Key: key, Source: source,
		SourceSHA256: hex.EncodeToString(sum[:]), ProofsSHA256: hex.EncodeToString(ps[:])})
	if err != nil {
		return err
	}
	if err := writeAtomic(dir, proofsPath(dir, key), proofs); err != nil {
		return err
	}
	return writeAtomic(dir, entryPath(dir, key), b)
}

func writeAtomic(dir, dst string, b []byte) error {
	tmp, err := os.CreateTemp(dir, ".tmp-")
	if err != nil {
		return err
	}
	defer os.Remove(tmp.Name())
	if _, err := tmp.Write(b); err != nil {
		tmp.Close()
		return err
	}
	if err := tmp.Close(); err != nil {
		return err
	}
	return os.Rename(tmp.Name(), dst)
}

// Clean removes the entries (files named <key>.json and <key>.proofs) and leftover temp files
// under dir, and the directory itself when it is then empty. Nothing else is
// touched, even if $DOMAINC_CACHE_DIR points somewhere unexpected. It returns
// the number of entries removed.
func Clean(dir string) (int, error) {
	if _, err := os.Lstat(dir); errors.Is(err, fs.ErrNotExist) {
		return 0, nil
	}
	if err := checkDir(dir); err != nil {
		return 0, err
	}
	ents, err := os.ReadDir(dir)
	if err != nil {
		return 0, err
	}
	n := 0
	for _, e := range ents {
		name := e.Name()
		isEntry := strings.HasSuffix(name, ".json") && validKey(strings.TrimSuffix(name, ".json"))
		isProofs := strings.HasSuffix(name, ".proofs") && validKey(strings.TrimSuffix(name, ".proofs"))
		if !e.Type().IsRegular() || !(isEntry || isProofs || strings.HasPrefix(name, ".tmp-")) {
			continue
		}
		if err := os.Remove(filepath.Join(dir, name)); err != nil {
			return n, err
		}
		if isEntry {
			n++
		}
	}
	_ = os.Remove(dir) // only succeeds when empty
	return n, nil
}
