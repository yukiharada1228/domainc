// Package config reads domainc.toml. Only the subset of TOML used by
// domainc is accepted (sections, `key = "string"` and `key = integer`);
// anything else, including unknown keys, is an error.
package config

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"os"
	"regexp"
	"strconv"
	"strings"
)

// FileName is the default configuration file.
const FileName = "domainc.toml"

type Config struct {
	SchemaVersion int
	ProjectRoot   string
	Entry         string
	CompilerDir   string
	Verification  string
	Target        string
	OutputDir     string
}

func Default() Config {
	return Config{SchemaVersion: 1, ProjectRoot: ".", Verification: "strict", Target: "typescript", OutputDir: "generated"}
}

var ErrConfig = errors.New("invalid domainc.toml")

func errf(line int, format string, a ...any) error {
	return fmt.Errorf("%w: line %d: %s", ErrConfig, line, fmt.Sprintf(format, a...))
}

// known keys per section and how to set them
var setters = map[string]func(*Config, string, int, bool) error{
	".schema_version": func(c *Config, _ string, n int, isInt bool) error {
		if !isInt {
			return errors.New("schema_version must be an integer")
		}
		c.SchemaVersion = n
		return nil
	},
	"project.root":          str(func(c *Config, v string) { c.ProjectRoot = v }),
	"project.entry":         str(func(c *Config, v string) { c.Entry = v }),
	"compiler.dir":          str(func(c *Config, v string) { c.CompilerDir = v }),
	"compiler.verification": str(func(c *Config, v string) { c.Verification = v }),
	"output.target":         str(func(c *Config, v string) { c.Target = v }),
	"output.dir":            str(func(c *Config, v string) { c.OutputDir = v }),
}

func str(f func(*Config, string)) func(*Config, string, int, bool) error {
	return func(c *Config, s string, _ int, isInt bool) error {
		if isInt {
			return errors.New("expected a string")
		}
		f(c, s)
		return nil
	}
}

// Parse parses the restricted TOML subset.
func Parse(data []byte) (Config, error) {
	c := Default()
	section := ""
	seen := map[string]bool{}
	seenSection := map[string]bool{}
	sc := bufio.NewScanner(bytes.NewReader(data))
	ln := 0
	for sc.Scan() {
		ln++
		line := strings.TrimSpace(stripComment(sc.Text()))
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "[") {
			if !strings.HasSuffix(line, "]") || strings.HasPrefix(line, "[[") {
				return c, errf(ln, "malformed section header")
			}
			section = strings.TrimSpace(line[1 : len(line)-1])
			if section != "project" && section != "compiler" && section != "output" {
				return c, errf(ln, "unknown section [%s]", section)
			}
			if seenSection[section] {
				return c, errf(ln, "duplicate section [%s]", section)
			}
			seenSection[section] = true
			continue
		}
		k, v, ok := strings.Cut(line, "=")
		if !ok {
			return c, errf(ln, "expected key = value")
		}
		key := section + "." + strings.TrimSpace(k)
		set, known := setters[key]
		if !known {
			return c, errf(ln, "unknown key %q", key)
		}
		if seen[key] {
			return c, errf(ln, "duplicate key %q", key)
		}
		seen[key] = true
		v = strings.TrimSpace(v)
		var err error
		if strings.HasPrefix(v, "\"") {
			s, ok := parseBasicString(v)
			if !ok {
				return c, errf(ln, "bad string %s (only \\\" and \\\\ escapes are supported)", v)
			}
			err = set(&c, s, 0, false)
		} else {
			if !decimalRe.MatchString(v) {
				return c, errf(ln, "unsupported value %s (only strings and decimal integers)", v)
			}
			n, perr := strconv.Atoi(v)
			if perr != nil {
				return c, errf(ln, "integer out of range: %s", v)
			}
			err = set(&c, "", n, true)
		}
		if err != nil {
			return c, errf(ln, "%s: %v", key, err)
		}
	}
	if err := sc.Err(); err != nil {
		return c, err
	}
	if c.ProjectRoot != "." {
		return c, fmt.Errorf("%w: project.root must be \".\" (paths are relative to the current directory)", ErrConfig)
	}
	if c.SchemaVersion != 1 {
		return c, fmt.Errorf("%w: unsupported schema_version %d", ErrConfig, c.SchemaVersion)
	}
	if c.Verification != "strict" {
		return c, fmt.Errorf("%w: compiler.verification must be \"strict\" (the only implemented mode)", ErrConfig)
	}
	if c.Target != "typescript" {
		return c, fmt.Errorf("%w: output.target must be \"typescript\"", ErrConfig)
	}
	return c, nil
}

var decimalRe = regexp.MustCompile(`^(0|-?[1-9][0-9]*)$`)

// parseBasicString accepts "..." with only \" and \\ escapes.
func parseBasicString(v string) (string, bool) {
	if len(v) < 2 || v[0] != '"' || v[len(v)-1] != '"' {
		return "", false
	}
	var b strings.Builder
	in := v[1 : len(v)-1]
	for i := 0; i < len(in); i++ {
		ch := in[i]
		switch {
		case ch == '\\':
			if i+1 >= len(in) || (in[i+1] != '"' && in[i+1] != '\\') {
				return "", false
			}
			b.WriteByte(in[i+1])
			i++
		case ch == '"':
			return "", false
		default:
			b.WriteByte(ch)
		}
	}
	return b.String(), true
}

// stripComment removes a trailing # comment outside strings (escape-aware).
func stripComment(s string) string {
	inStr, esc := false, false
	for i := 0; i < len(s); i++ {
		ch := s[i]
		switch {
		case esc:
			esc = false
		case inStr && ch == '\\':
			esc = true
		case ch == '"':
			inStr = !inStr
		case ch == '#' && !inStr:
			return s[:i]
		}
	}
	return s
}

// Load reads path; a missing file yields (Default, false, nil).
func Load(path string) (Config, bool, error) {
	b, err := os.ReadFile(path)
	if errors.Is(err, os.ErrNotExist) {
		return Default(), false, nil
	}
	if err != nil {
		return Default(), false, err
	}
	c, err := Parse(b)
	return c, true, err
}

// Template is written by `domainc init`.
func Template(entry, compilerDir string) string {
	return fmt.Sprintf(`schema_version = 1

[project]
root = "."
entry = %q        # a registered entry point (see compiler/Registry.lean)

[compiler]
dir = %q          # Lean compiler project (lean-toolchain, built worker)
verification = "strict"

[output]
target = "typescript"
dir = "generated"
`, entry, compilerDir)
}
