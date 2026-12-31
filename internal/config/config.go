// Package config reads domainc.toml. Only the subset of TOML used by
// domainc is accepted (sections, `key = "string"` and `key = integer`);
// anything else, including unknown keys, is an error. Project-side domains
// (#83, ADR-0033) add `[trust]`, `[[domain]]` tables, booleans and one-line
// arrays of strings. Project-side sagas (ADR-0067 stage 3d) add `[[saga]]`
// tables.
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
	// TrustProjectLean is the explicit opt-in (`[trust] run_project_lean =
	// true`) that lets domainc compile and load the project's Lean files.
	// Without it no project Lean code is ever run (ADR-0033).
	TrustProjectLean bool
	// Domains are project-side entry points (`[[domain]]`, and `[[saga]]`
	// with Saga set), registered like the entries of compiler/Registry.lean,
	// in the order of the file.
	Domains []Domain
}

// Domain mirrors DomainC.Worker.Entry. Names are fully qualified Lean names;
// Source is a .lean file relative to the project root.
type Domain struct {
	Name           string   `json:"name"`
	Module         string   `json:"module"`
	Source         string   `json:"source"`
	Safety         []string `json:"safety"`
	IRDecls        []string `json:"irDecls,omitempty"`
	DataDecider    bool     `json:"dataDecider,omitempty"`
	Machine        string   `json:"machine,omitempty"`
	Decider        string   `json:"decider,omitempty"`
	InvariantCheck string   `json:"invariantCheck,omitempty"`
	Abstraction    []string `json:"abstraction,omitempty"`
	AbstractDomain string   `json:"abstractDomain,omitempty"`
	EventSchemas   []string `json:"eventSchemas,omitempty"`
	Upcasts        []string `json:"upcasts,omitempty"`
	UpcastValidity []string `json:"upcastValidity,omitempty"`
	// LegacyEventSchema (ADR-0065): the event schema (1 to the decider's) of
	// the events stored without one; nil: not declared.
	LegacyEventSchema *int `json:"legacyEventSchema,omitempty"`
	// Projections are read models (ADR-0048) as triples: name, initial, apply.
	Projections []string `json:"projections,omitempty"`
	// Queries are pairs: read model name, function (ADR-0048).
	Queries []string `json:"queries,omitempty"`
	// Saga: a `[[saga]]` table (ADR-0067 stage 3d).
	Saga bool `json:"saga,omitempty"`
	// SagaObligations are pairs: obligation id, theorem (`saga.terminates`,
	// `saga.compensates`, `saga.compensation_accepted.<name>`,
	// `saga.net_effect.<name>`), built from the keys below.
	SagaObligations      []string `json:"sagaObligations,omitempty"`
	Terminates           string   `json:"-"`
	Compensates          string   `json:"-"`
	CompensationAccepted []string `json:"-"`
	NetEffect            []string `json:"-"`
}

// FindDomain returns the project-side domain called name.
func (c Config) FindDomain(name string) (Domain, bool) {
	for _, d := range c.Domains {
		if d.Name == name {
			return d, true
		}
	}
	return Domain{}, false
}

func Default() Config {
	return Config{SchemaVersion: 1, ProjectRoot: ".", Verification: "strict", Target: "typescript", OutputDir: "generated"}
}

var ErrConfig = errors.New("invalid domainc.toml")

func errf(line int, format string, a ...any) error {
	return fmt.Errorf("%w: line %d: %s", ErrConfig, line, fmt.Sprintf(format, a...))
}

// value is a parsed right-hand side: exactly one of the fields is used.
type value struct {
	kind string // "string" | "int" | "bool" | "array"
	s    string
	n    int
	b    bool
	arr  []string
}

// known keys per section and how to set them
var setters = map[string]func(*Config, value) error{
	".schema_version": func(c *Config, v value) error {
		if v.kind != "int" {
			return errors.New("schema_version must be an integer")
		}
		c.SchemaVersion = v.n
		return nil
	},
	"project.root":          str(func(c *Config, v string) { c.ProjectRoot = v }),
	"project.entry":         str(func(c *Config, v string) { c.Entry = v }),
	"compiler.dir":          str(func(c *Config, v string) { c.CompilerDir = v }),
	"compiler.verification": str(func(c *Config, v string) { c.Verification = v }),
	"output.target":         str(func(c *Config, v string) { c.Target = v }),
	"output.dir":            str(func(c *Config, v string) { c.OutputDir = v }),
	"trust.run_project_lean": func(c *Config, v value) error {
		if v.kind != "bool" {
			return errors.New("expected true or false")
		}
		c.TrustProjectLean = v.b
		return nil
	},
	"domain.name":            dstr(func(d *Domain, v string) { d.Name = v }),
	"domain.module":          dstr(func(d *Domain, v string) { d.Module = v }),
	"domain.source":          dstr(func(d *Domain, v string) { d.Source = v }),
	"domain.machine":         dstr(func(d *Domain, v string) { d.Machine = v }),
	"domain.decider":         dstr(func(d *Domain, v string) { d.Decider = v }),
	"domain.invariant_check": dstr(func(d *Domain, v string) { d.InvariantCheck = v }),
	"domain.abstract_domain": dstr(func(d *Domain, v string) { d.AbstractDomain = v }),
	"domain.safety":          darr(func(d *Domain, v []string) { d.Safety = v }),
	"domain.ir_decls":        darr(func(d *Domain, v []string) { d.IRDecls = v }),
	"domain.abstraction":     darr(func(d *Domain, v []string) { d.Abstraction = v }),
	"domain.event_schemas":   darr(func(d *Domain, v []string) { d.EventSchemas = v }),
	"domain.upcasts":         darr(func(d *Domain, v []string) { d.Upcasts = v }),
	"domain.upcast_validity": darr(func(d *Domain, v []string) { d.UpcastValidity = v }),
	"domain.legacy_event_schema": func(c *Config, v value) error {
		if v.kind != "int" {
			return errors.New("expected an integer (an event schema, from 1)")
		}
		n := v.n
		c.Domains[len(c.Domains)-1].LegacyEventSchema = &n
		return nil
	},
	"domain.projections": darr(func(d *Domain, v []string) { d.Projections = v }),
	"domain.queries":     darr(func(d *Domain, v []string) { d.Queries = v }),
	// ADR-0067 stage 3d: a saga
	"saga.name":                  dstr(func(d *Domain, v string) { d.Name = v }),
	"saga.module":                dstr(func(d *Domain, v string) { d.Module = v }),
	"saga.source":                dstr(func(d *Domain, v string) { d.Source = v }),
	"saga.safety":                darr(func(d *Domain, v []string) { d.Safety = v }),
	"saga.ir_decls":              darr(func(d *Domain, v []string) { d.IRDecls = v }),
	"saga.terminates":            dstr(func(d *Domain, v string) { d.Terminates = v }),
	"saga.compensates":           dstr(func(d *Domain, v string) { d.Compensates = v }),
	"saga.compensation_accepted": darr(func(d *Domain, v []string) { d.CompensationAccepted = v }),
	"saga.net_effect":            darr(func(d *Domain, v []string) { d.NetEffect = v }),
	"domain.data_decider": func(c *Config, v value) error {
		if v.kind != "bool" {
			return errors.New("expected true or false")
		}
		c.Domains[len(c.Domains)-1].DataDecider = v.b
		return nil
	},
}

func str(f func(*Config, string)) func(*Config, value) error {
	return func(c *Config, v value) error {
		if v.kind != "string" {
			return errors.New("expected a string")
		}
		f(c, v.s)
		return nil
	}
}

func dstr(f func(*Domain, string)) func(*Config, value) error {
	return func(c *Config, v value) error {
		if v.kind != "string" {
			return errors.New("expected a string")
		}
		f(&c.Domains[len(c.Domains)-1], v.s)
		return nil
	}
}

func darr(f func(*Domain, []string)) func(*Config, value) error {
	return func(c *Config, v value) error {
		if v.kind != "array" {
			return errors.New("expected an array of strings")
		}
		f(&c.Domains[len(c.Domains)-1], v.arr)
		return nil
	}
}

// parseValue parses a string, a decimal integer, true/false, or a one-line
// array of strings.
func parseValue(v string) (value, error) {
	switch {
	case strings.HasPrefix(v, "\""):
		s, ok := parseBasicString(v)
		if !ok {
			return value{}, fmt.Errorf("bad string %s (only \\\" and \\\\ escapes are supported)", v)
		}
		return value{kind: "string", s: s}, nil
	case v == "true" || v == "false":
		return value{kind: "bool", b: v == "true"}, nil
	case strings.HasPrefix(v, "["):
		if !strings.HasSuffix(v, "]") {
			return value{}, fmt.Errorf("arrays must be written on one line: %s", v)
		}
		inner := strings.TrimSpace(v[1 : len(v)-1])
		arr := []string{}
		for inner != "" {
			if !strings.HasPrefix(inner, "\"") {
				return value{}, fmt.Errorf("only arrays of strings are supported: %s", v)
			}
			end := closingQuote(inner)
			if end < 0 {
				return value{}, fmt.Errorf("unterminated string in %s", v)
			}
			s, ok := parseBasicString(inner[:end+1])
			if !ok {
				return value{}, fmt.Errorf("bad string in %s", v)
			}
			arr = append(arr, s)
			inner = strings.TrimSpace(inner[end+1:])
			if inner == "" {
				break
			}
			if !strings.HasPrefix(inner, ",") {
				return value{}, fmt.Errorf("expected ',' in %s", v)
			}
			inner = strings.TrimSpace(inner[1:])
		}
		return value{kind: "array", arr: arr}, nil
	default:
		if !decimalRe.MatchString(v) {
			return value{}, fmt.Errorf("unsupported value %s (only strings, decimal integers, true/false and arrays of strings)", v)
		}
		n, err := strconv.Atoi(v)
		if err != nil {
			return value{}, fmt.Errorf("integer out of range: %s", v)
		}
		return value{kind: "int", n: n}, nil
	}
}

// closingQuote returns the index of the quote closing the string that starts
// at s[0] (escape-aware), or -1.
func closingQuote(s string) int {
	for i := 1; i < len(s); i++ {
		switch s[i] {
		case '\\':
			i++
		case '"':
			return i
		}
	}
	return -1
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
		if strings.HasPrefix(line, "[[") {
			table := ""
			if len(line) >= 4 && strings.HasSuffix(line, "]]") {
				table = strings.TrimSpace(line[2 : len(line)-2])
			}
			if table != "domain" && table != "saga" {
				return c, errf(ln, "only [[domain]] and [[saga]] tables are supported")
			}
			section = table
			c.Domains = append(c.Domains, Domain{Saga: table == "saga"})
			for k := range seen {
				if strings.HasPrefix(k, "domain.") || strings.HasPrefix(k, "saga.") {
					delete(seen, k)
				}
			}
			continue
		}
		if strings.HasPrefix(line, "[") {
			if !strings.HasSuffix(line, "]") {
				return c, errf(ln, "malformed section header")
			}
			section = strings.TrimSpace(line[1 : len(line)-1])
			if section != "project" && section != "compiler" && section != "output" && section != "trust" {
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
		val, perr := parseValue(v)
		if perr != nil {
			return c, errf(ln, "%v", perr)
		}
		err := set(&c, val)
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
	if err := validateDomains(c.Domains); err != nil {
		return c, fmt.Errorf("%w: %v", ErrConfig, err)
	}
	return c, nil
}

var leanNameRe = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$`)

// readModelNameRe: the name of a read model (ADR-0048), used in file and type names.
var readModelNameRe = regexp.MustCompile(`^[a-z][A-Za-z0-9]*$`)

// obligationNameRe: the <name> of `saga.compensation_accepted.<name>` and
// `saga.net_effect.<name>` (ADR-0067).
var obligationNameRe = regexp.MustCompile(`^[a-z][A-Za-z0-9_]*$`)

// sagaObligations checks the obligations of a [[saga]] table and returns
// them as pairs (id, theorem). `saga.terminates`, `saga.compensates` and at
// least one `saga.compensation_accepted` are required (ADR-0067).
func sagaObligations(d Domain) ([]string, error) {
	if d.Terminates == "" || d.Compensates == "" || len(d.CompensationAccepted) == 0 {
		return nil, errors.New("terminates, compensates and compensation_accepted are required for a saga")
	}
	out := []string{"saga.terminates", d.Terminates, "saga.compensates", d.Compensates}
	seen := map[string]bool{}
	for _, g := range []struct {
		key, prefix string
		pairs       []string
	}{{"compensation_accepted", "saga.compensation_accepted.", d.CompensationAccepted}, {"net_effect", "saga.net_effect.", d.NetEffect}} {
		if len(g.pairs)%2 != 0 {
			return nil, fmt.Errorf("%s must be pairs: name, theorem", g.key)
		}
		for j := 0; j < len(g.pairs); j += 2 {
			id := g.prefix + g.pairs[j]
			if !obligationNameRe.MatchString(g.pairs[j]) || seen[id] {
				return nil, fmt.Errorf("%s: name %q must be a distinct identifier [a-z][A-Za-z0-9_]*", g.key, g.pairs[j])
			}
			seen[id] = true
			out = append(out, id, g.pairs[j+1])
		}
	}
	for j := 1; j < len(out); j += 2 {
		if !leanNameRe.MatchString(out[j]) {
			return nil, fmt.Errorf("%q is not a Lean name", out[j])
		}
	}
	return out, nil
}

// validateDomains checks [[domain]] and [[saga]] tables: required keys, Lean
// names, and a source path that stays inside the project. For a saga it
// fills SagaObligations.
func validateDomains(ds []Domain) error {
	names := map[string]bool{}
	for i := range ds {
		d := ds[i]
		where := fmt.Sprintf("[[domain]] #%d", i+1)
		if d.Saga {
			where = fmt.Sprintf("[[saga]] #%d", i+1)
			obs, err := sagaObligations(d)
			if err != nil {
				return fmt.Errorf("%s: %v", where, err)
			}
			ds[i].SagaObligations = obs
		}
		if d.Name == "" || d.Module == "" || d.Source == "" {
			return fmt.Errorf("%s: name, module and source are required", where)
		}
		if names[d.Name] {
			return fmt.Errorf("%s: duplicate domain name %q", where, d.Name)
		}
		names[d.Name] = true
		if !leanNameRe.MatchString(d.Module) {
			return fmt.Errorf("%s: module %q is not a Lean module name", where, d.Module)
		}
		for _, n := range append(append(append(append(append([]string{}, d.Safety...), d.IRDecls...), d.EventSchemas...), d.Upcasts...), d.UpcastValidity...) {
			if !leanNameRe.MatchString(n) {
				return fmt.Errorf("%s: %q is not a Lean name", where, n)
			}
		}
		for _, n := range []string{d.Machine, d.Decider, d.InvariantCheck, d.AbstractDomain} {
			if n != "" && !leanNameRe.MatchString(n) {
				return fmt.Errorf("%s: %q is not a Lean name", where, n)
			}
		}
		// ADR-0065: the event schema of the events stored without one
		if d.LegacyEventSchema != nil {
			if len(d.EventSchemas) == 0 {
				return fmt.Errorf("%s: legacy_event_schema needs event_schemas (it names one of them)", where)
			}
			if n := *d.LegacyEventSchema; n < 1 || n > len(d.EventSchemas) {
				return fmt.Errorf("%s: legacy_event_schema = %d is not one of the event schemas (1 to %d)", where, n, len(d.EventSchemas))
			}
		}
		// ADR-0048: read models and their queries
		if len(d.Projections)%3 != 0 {
			return fmt.Errorf("%s: projections must be triples: read model name, initial, apply", where)
		}
		models := map[string]bool{}
		for j := 0; j < len(d.Projections); j += 3 {
			name := d.Projections[j]
			if !readModelNameRe.MatchString(name) || models[name] {
				return fmt.Errorf("%s: read model name %q must be a distinct identifier [a-z][A-Za-z0-9]*", where, name)
			}
			models[name] = true
			for _, n := range d.Projections[j+1 : j+3] {
				if !leanNameRe.MatchString(n) {
					return fmt.Errorf("%s: %q is not a Lean name", where, n)
				}
			}
		}
		if len(d.Queries)%2 != 0 {
			return fmt.Errorf("%s: queries must be pairs: read model name, function", where)
		}
		for j := 0; j < len(d.Queries); j += 2 {
			if !models[d.Queries[j]] {
				return fmt.Errorf("%s: query %q names the read model %q, which is not in projections", where, d.Queries[j+1], d.Queries[j])
			}
			if !leanNameRe.MatchString(d.Queries[j+1]) {
				return fmt.Errorf("%s: %q is not a Lean name", where, d.Queries[j+1])
			}
		}
		if len(d.Abstraction) != 0 && len(d.Abstraction) != 3 {
			return fmt.Errorf("%s: abstraction must be [absState, decide, evolve]", where)
		}
		for _, n := range d.Abstraction {
			if !leanNameRe.MatchString(n) {
				return fmt.Errorf("%s: %q is not a Lean name", where, n)
			}
		}
		if err := checkSource(d.Source); err != nil {
			return fmt.Errorf("%s: source %q: %v", where, d.Source, err)
		}
	}
	return nil
}

// checkSource accepts a relative path to a .lean file inside the project.
func checkSource(p string) error {
	if !strings.HasSuffix(p, ".lean") {
		return errors.New("must be a .lean file")
	}
	if strings.HasPrefix(p, "/") || strings.Contains(p, "\\") || strings.Contains(p, ":") {
		return errors.New("must be a relative path with '/' separators")
	}
	for _, part := range strings.Split(p, "/") {
		if part == ".." || part == "" {
			return errors.New("must stay inside the project (no '..' or empty components)")
		}
	}
	return nil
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
	dirLine := fmt.Sprintf("dir = %q          # Lean compiler project (lean-toolchain, built worker)", compilerDir)
	if compilerDir == "" {
		dirLine = "# dir = \"/path/to/domainc/compiler\"  # default: $DOMAINC_COMPILER_DIR, ./compiler, then compiler/ beside the installed domainc"
	}
	return fmt.Sprintf(`schema_version = 1

[project]
root = "."
entry = %q        # an entry point: compiler/Registry.lean, or a [[domain]] below

[compiler]
%s
verification = "strict"

[output]
target = "typescript"
dir = "generated"

# Project-side domains (ADR-0033). Running them compiles this repository's
# Lean files, which can execute arbitrary code: opt in only if you trust it.
# [trust]
# run_project_lean = true
#
# [[domain]]
# name = "MyDomain"
# module = "MyDomain"
# source = "spec/MyDomain.lean"
# safety = ["MyDomain.some_theorem"]
# ir_decls = ["MyDomain.decide", "MyDomain.evolve"]
#
# A saga over domains (ADR-0067): its module imports theirs (list them first).
# [[saga]]
# name = "MySaga"
# module = "MySaga"
# source = "spec/MySaga.lean"
# safety = []
# ir_decls = ["MySaga.initial", "MySaga.react", "MySaga.terminal", "MySaga.completed", "MySaga.replyTo", "MySaga.reply"]
# terminates = "MySaga.terminates"
# compensates = "MySaga.compensates"
# compensation_accepted = ["release", "MySaga.release_accepted"]
`, entry, dirLine)
}
