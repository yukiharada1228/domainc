// Package project validates worker artifacts and publishes them into the
// output directory without escaping it, following symlinks, or overwriting
// hand-written files.
package project

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/yukiharada1228/domainc/internal/protocol"
)

// ManifestName is the file recording what domainc generated in an output dir.
const ManifestName = "domainc-manifest.json"

var ErrPath = errors.New("unsafe path")

// ValidateArtifactName accepts only a flat file name (no directories), so a
// symlinked subdirectory inside the output dir can never be traversed. This
// is the rule for every output except a layout (ValidateLayoutArtifact).
func ValidateArtifactName(p string) error {
	if err := ValidateRelPath(p); err != nil {
		return err
	}
	if strings.Contains(p, "/") || strings.HasPrefix(p, ".") {
		return fmt.Errorf("%w: artifact %q must be a flat, non-hidden file name", ErrPath, p)
	}
	return nil
}

// maxLayoutDepth bounds the segments of a layout artifact (ADR-0047 needs four).
const maxLayoutDepth = 6

// ValidateLayoutArtifact is the rule for the artifacts of a layout
// (`generate --arch`, ADR-0047), which places files in subdirectories: a
// clean relative path without hidden segments. Publish refuses to go
// through a symlink for any directory of the path (checkParents).
func ValidateLayoutArtifact(p string) error {
	if err := ValidateRelPath(p); err != nil {
		return err
	}
	segs := strings.Split(p, "/")
	if len(segs) > maxLayoutDepth {
		return fmt.Errorf("%w: artifact %q is nested too deeply", ErrPath, p)
	}
	for _, seg := range segs {
		if strings.HasPrefix(seg, ".") {
			return fmt.Errorf("%w: artifact %q must not have hidden segments", ErrPath, p)
		}
	}
	return nil
}

// validateArtifact applies the rule of the output kind.
func validateArtifact(p string, layout bool) error {
	if layout {
		return ValidateLayoutArtifact(p)
	}
	return ValidateArtifactName(p)
}

// checkParents verifies that every existing directory on the way from
// outDir to the artifact is a real directory (never a symlink or a file).
func checkParents(outDir, rel string) error {
	segs := strings.Split(rel, "/")
	cur := outDir
	for _, seg := range segs[:len(segs)-1] {
		cur = filepath.Join(cur, seg)
		fi, err := os.Lstat(cur)
		if errors.Is(err, fs.ErrNotExist) {
			return nil
		}
		if err != nil {
			return err
		}
		if fi.Mode()&fs.ModeSymlink != 0 || !fi.IsDir() {
			return fmt.Errorf("%w: %s is not a directory", ErrPath, cur)
		}
	}
	return nil
}

// removeEmptyParents removes the directories of rel that became empty
// (never outDir itself); a directory with other content stays.
func removeEmptyParents(outDir, rel string) {
	for d := filepath.Dir(filepath.FromSlash(rel)); d != "." && d != string(filepath.Separator); d = filepath.Dir(d) {
		if os.Remove(filepath.Join(outDir, d)) != nil {
			return
		}
	}
}

// ValidateRelPath accepts only clean, relative, slash-separated paths that
// stay inside the base directory.
func ValidateRelPath(p string) error {
	if p == "" || filepath.IsAbs(p) || strings.HasPrefix(p, "/") || strings.Contains(p, "\\") {
		return fmt.Errorf("%w: %q must be a relative path", ErrPath, p)
	}
	if filepath.ToSlash(filepath.Clean(p)) != p {
		return fmt.Errorf("%w: %q is not clean", ErrPath, p)
	}
	for _, seg := range strings.Split(p, "/") {
		if seg == ".." || seg == "." || seg == "" {
			return fmt.Errorf("%w: %q contains a forbidden segment", ErrPath, p)
		}
	}
	if p == ManifestName {
		return fmt.Errorf("%w: %q is reserved", ErrPath, p)
	}
	return nil
}

// ValidateOutDir checks a user-supplied output directory: relative, no `..`,
// and no symlink in any existing component (relative to base).
func ValidateOutDir(base, out string) (string, error) {
	if err := ValidateRelPath(filepath.ToSlash(out)); err != nil {
		return "", err
	}
	cur := base
	for _, seg := range strings.Split(filepath.ToSlash(out), "/") {
		cur = filepath.Join(cur, seg)
		fi, err := os.Lstat(cur)
		if errors.Is(err, fs.ErrNotExist) {
			break
		}
		if err != nil {
			return "", err
		}
		if fi.Mode()&fs.ModeSymlink != 0 {
			return "", fmt.Errorf("%w: %q is a symlink", ErrPath, cur)
		}
		if !fi.IsDir() {
			return "", fmt.Errorf("%w: %q is not a directory", ErrPath, cur)
		}
	}
	return filepath.Join(base, out), nil
}

func sha256File(p string) (string, error) {
	b, err := os.ReadFile(p)
	if err != nil {
		return "", err
	}
	h := sha256.Sum256(b)
	return hex.EncodeToString(h[:]), nil
}

// InspectStaging verifies that staging contains exactly the listed artifacts as
// regular files (no symlinks, no extras) and returns them with sha256 filled.
// Artifacts are flat file names; subdirectories are accepted only for a
// layout (ADR-0047).
func InspectStaging(staging string, arts []protocol.Artifact, layout bool) ([]protocol.Artifact, error) {
	want := map[string]bool{}
	for _, a := range arts {
		if err := validateArtifact(a.Path, layout); err != nil {
			return nil, err
		}
		if want[a.Path] {
			return nil, fmt.Errorf("%w: duplicate artifact %q", ErrPath, a.Path)
		}
		want[a.Path] = true
	}
	seen := map[string]bool{}
	err := filepath.WalkDir(staging, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if p == staging {
			return nil
		}
		rel, _ := filepath.Rel(staging, p)
		rel = filepath.ToSlash(rel)
		if d.Type()&fs.ModeSymlink != 0 {
			return fmt.Errorf("%w: worker produced symlink %q", ErrPath, rel)
		}
		if d.IsDir() {
			if !layout {
				return fmt.Errorf("%w: worker produced directory %q", ErrPath, rel)
			}
			return nil
		}
		if !d.Type().IsRegular() {
			return fmt.Errorf("%w: %q is not a regular file", ErrPath, rel)
		}
		if !want[rel] {
			return fmt.Errorf("%w: unexpected file %q in worker output", ErrPath, rel)
		}
		seen[rel] = true
		return nil
	})
	if err != nil {
		return nil, err
	}
	out := make([]protocol.Artifact, 0, len(arts))
	for _, a := range arts {
		if !seen[a.Path] {
			return nil, fmt.Errorf("%w: artifact %q missing from worker output", ErrPath, a.Path)
		}
		sum, err := sha256File(filepath.Join(staging, a.Path))
		if err != nil {
			return nil, err
		}
		out = append(out, protocol.Artifact{Path: a.Path, SHA256: sum})
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Path < out[j].Path })
	return out, nil
}

// Manifest is written next to generated files. It contains no time stamps or
// absolute paths, so identical inputs give identical bytes.
type Manifest struct {
	SchemaVersion int    `json:"schemaVersion"`
	Entry         string `json:"entry"`
	Target        string `json:"target"`
	// Arch is the layout of the output ("clean", ADR-0047); empty for the
	// plain output of one module.
	Arch            string                `json:"arch,omitempty"`
	ProtocolVersion int                   `json:"protocolVersion"`
	Verification    protocol.Verification `json:"verification"`
	Obligations     []protocol.Obligation `json:"obligations"`
	Artifacts       []protocol.Artifact   `json:"artifacts"`
	EventSchemas    []EventSchema         `json:"eventSchemas,omitempty"`
	// Diagnostics are the worker's warnings for this output (#175), e.g.
	// why `ir` stayed not_verified; omitted when there are none.
	Diagnostics []protocol.Diagnostic `json:"diagnostics,omitempty"`
}

// EventSchema identifies the latest event schema of an event-sourced entry
// (ES Epic E07). Changing the schema requires a new version with a proved
// upcast; the same version with a different schema is refused.
type EventSchema struct {
	Version int    `json:"version"`
	Type    string `json:"type"`
	SHA256  string `json:"sha256"`
}

// ErrSchemaChange marks an incompatible event schema change.
var ErrSchemaChange = errors.New("incompatible event schema change")

// CheckEventSchemas compares the schema versions with those recorded in
// outDir. Refused: dropping the schemas, removing versions, or changing any
// already-recorded version in place (only appending new versions is allowed;
// each new version needs a proved upcast, enforced by the worker).
// The baseline is per output directory.
func CheckEventSchemas(outDir string, next []EventSchema) error {
	prev, err := readManifest(outDir)
	if err != nil || prev == nil || len(prev.EventSchemas) == 0 {
		return err
	}
	if len(next) == 0 {
		return fmt.Errorf("%w: the entry no longer declares its event schemas (recorded: %d versions)", ErrSchemaChange, len(prev.EventSchemas))
	}
	if len(next) < len(prev.EventSchemas) {
		return fmt.Errorf("%w: versions went from %d down to %d", ErrSchemaChange, len(prev.EventSchemas), len(next))
	}
	for i, p := range prev.EventSchemas {
		if next[i].Version != p.Version || next[i].SHA256 != p.SHA256 {
			return fmt.Errorf("%w: recorded version %d (%s) was changed in place; add a new version with a proved upcast instead", ErrSchemaChange, p.Version, p.Type)
		}
	}
	return nil
}

func readManifest(outDir string) (*Manifest, error) {
	b, err := os.ReadFile(filepath.Join(outDir, ManifestName))
	if errors.Is(err, fs.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	var m Manifest
	if err := json.Unmarshal(b, &m); err != nil {
		return nil, fmt.Errorf("existing %s is invalid: %w", ManifestName, err)
	}
	return &m, nil
}

// ErrWouldOverwrite is returned when publishing would replace a file that
// domainc did not generate (not listed in the existing manifest).
var ErrWouldOverwrite = errors.New("refusing to overwrite a file not generated by domainc")

// Publish moves verified artifacts from staging into outDir. All checks are
// done before anything in outDir is touched.
func Publish(staging, outDir string, m Manifest) error {
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return err
	}
	prev, err := readManifest(outDir)
	if err != nil {
		return err
	}
	owned := map[string]bool{}
	if prev != nil {
		for _, a := range prev.Artifacts {
			owned[a.Path] = true
		}
	}
	layout := m.Arch != ""
	for _, a := range m.Artifacts {
		if err := validateArtifact(a.Path, layout); err != nil {
			return err
		}
		if err := checkParents(outDir, a.Path); err != nil {
			return err
		}
		dst := filepath.Join(outDir, a.Path)
		fi, err := os.Lstat(dst)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return err
		}
		if fi.Mode()&fs.ModeSymlink != 0 || !fi.Mode().IsRegular() {
			return fmt.Errorf("%w: %s is not a regular file", ErrPath, dst)
		}
		if !owned[a.Path] {
			return fmt.Errorf("%w: %s", ErrWouldOverwrite, dst)
		}
	}
	mb, err := json.MarshalIndent(m, "", "  ")
	if err != nil {
		return err
	}
	mb = append(mb, '\n')
	if err := os.WriteFile(filepath.Join(staging, ManifestName), mb, 0o644); err != nil {
		return err
	}
	// Swap files in with rollback: existing owned files are moved into the
	// staging backup dir first; on any failure everything is restored, so a
	// failed publish leaves the previous outputs and manifest intact.
	backup := filepath.Join(staging, ".backup")
	if err := os.Mkdir(backup, 0o755); err != nil {
		return err
	}
	names := []string{}
	current := map[string]bool{}
	for _, a := range m.Artifacts {
		names = append(names, a.Path)
		current[a.Path] = true
	}
	names = append(names, ManifestName)
	// A layout (ADR-0047) has one file per use case: when a command is
	// removed, the files generated for it earlier are removed too. Only for
	// the same layout and target, and only files the previous manifest lists.
	var stale []string
	if prev != nil && layout && prev.Arch == m.Arch && prev.Target == m.Target {
		for _, a := range prev.Artifacts {
			if current[a.Path] || ValidateLayoutArtifact(a.Path) != nil || checkParents(outDir, a.Path) != nil {
				continue
			}
			if fi, err := os.Lstat(filepath.Join(outDir, a.Path)); err == nil && fi.Mode().IsRegular() {
				stale = append(stale, a.Path)
			}
		}
	}
	type moved struct {
		name   string
		hadOld bool
		isNew  bool
	}
	var done []moved
	rollback := func() {
		for i := len(done) - 1; i >= 0; i-- {
			d := done[i]
			dst := filepath.Join(outDir, d.name)
			if d.isNew {
				_ = os.Remove(dst)
			}
			if d.hadOld {
				_ = os.MkdirAll(filepath.Dir(dst), 0o755)
				_ = os.Rename(filepath.Join(backup, d.name), dst)
			} else {
				removeEmptyParents(outDir, d.name)
			}
		}
	}
	toBackup := func(n string) error {
		if err := os.MkdirAll(filepath.Dir(filepath.Join(backup, n)), 0o755); err != nil {
			return err
		}
		return os.Rename(filepath.Join(outDir, n), filepath.Join(backup, n))
	}
	for _, n := range names {
		dst := filepath.Join(outDir, n)
		hadOld := false
		if _, err := os.Lstat(dst); err == nil {
			if err := toBackup(n); err != nil {
				rollback()
				return err
			}
			hadOld = true
		}
		done = append(done, moved{n, hadOld, true})
		if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
			rollback()
			return err
		}
		if err := publishRename(filepath.Join(staging, n), dst); err != nil {
			rollback()
			return err
		}
	}
	for _, n := range stale {
		if err := toBackup(n); err != nil {
			rollback()
			return err
		}
		done = append(done, moved{n, true, false})
	}
	for _, n := range stale {
		removeEmptyParents(outDir, n)
	}
	return nil
}

// publishRename is a variable so tests can inject failures.
var publishRename = os.Rename
