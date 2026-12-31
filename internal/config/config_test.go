package config

import (
	"errors"
	"strings"
	"testing"
)

func TestParseTemplate(t *testing.T) {
	c, err := Parse([]byte(Template("Domain.Order", "compiler")))
	if err != nil || c.Entry != "Domain.Order" || c.CompilerDir != "compiler" || c.OutputDir != "generated" {
		t.Fatalf("%+v %v", c, err)
	}
}

func TestParseRejects(t *testing.T) {
	bad := map[string]string{
		"unknown key":     "[project]\nentri = \"x\"\n",
		"unknown section": "[build]\n",
		"duplicate":       "[project]\nentry = \"a\"\nentry = \"b\"\n",
		"bad value":       "[project]\nentry = x\n",
		"array table":     "[[project]]\n",
		"schema":          "schema_version = 2\n",
		"mode":            "[compiler]\nverification = \"lenient\"\n",
		"target":          "[output]\ntarget = \"rust\"\n",
		"string int":      "schema_version = \"1\"\n",
		"no equals":       "[project]\nentry\n",
		"plus int":        "schema_version = +1\n",
		"leading zero":    "schema_version = 01\n",
		"go escape":       "[project]\nentry = \"\\x41\"\n",
		"dup section":     "[project]\n[output]\n[project]\n",
		"root":            "[project]\nroot = \"src\"\n",
	}
	for name, in := range bad {
		if _, err := Parse([]byte(in)); !errors.Is(err, ErrConfig) {
			t.Errorf("%s: expected ErrConfig, got %v", name, err)
		}
	}
}

func TestComments(t *testing.T) {
	c, err := Parse([]byte("# top\n[project]\nentry = \"A#B\" # trailing\n"))
	if err != nil || c.Entry != "A#B" {
		t.Fatalf("%+v %v", c, err)
	}
}

func TestEscapedBackslashAndComment(t *testing.T) {
	c, err := Parse([]byte("[compiler]\ndir = \"C:\\\\\" # x\n"))
	if err != nil || c.CompilerDir != `C:\` {
		t.Fatalf("%q %v", c.CompilerDir, err)
	}
}

// #83: project-side domains and the explicit trust opt-in.
func TestParseDomains(t *testing.T) {
	in := `schema_version = 1
[trust]
run_project_lean = true

[[domain]]
name = "Booking.Rooms"
module = "Booking"
source = "spec/Booking.lean"
data_decider = true
safety = ["Booking.no_overlap", "Booking.replay_safe"]
ir_decls = ["Booking.decide", "Booking.evolve"]
abstraction = ["Booking.absState", "Booking.decide", "Booking.evolve"]

[[domain]]
name = "Other"
module = "Spec.Other"
source = "spec/Other.lean"
safety = []
`
	c, err := Parse([]byte(in))
	if err != nil {
		t.Fatal(err)
	}
	if !c.TrustProjectLean || len(c.Domains) != 2 {
		t.Fatalf("%+v", c)
	}
	d, ok := c.FindDomain("Booking.Rooms")
	if !ok || d.Module != "Booking" || !d.DataDecider || len(d.Safety) != 2 || d.Safety[1] != "Booking.replay_safe" || len(d.Abstraction) != 3 {
		t.Fatalf("%+v", d)
	}
	if o, _ := c.FindDomain("Other"); o.Safety == nil || len(o.Safety) != 0 || o.DataDecider {
		t.Fatalf("%+v", o)
	}
}

func TestTrustDefaultsOff(t *testing.T) {
	c, err := Parse([]byte("[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nsafety = [\"A.t\"]\n"))
	if err != nil || c.TrustProjectLean {
		t.Fatalf("%+v %v", c, err)
	}
}

func TestParseDomainRejects(t *testing.T) {
	bad := map[string]string{
		"missing module":  "[[domain]]\nname = \"A\"\nsource = \"A.lean\"\n",
		"dup name":        "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\n[[domain]]\nname = \"A\"\nmodule = \"B\"\nsource = \"B.lean\"\n",
		"escape source":   "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"../A.lean\"\n",
		"absolute source": "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"/tmp/A.lean\"\n",
		"not lean":        "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.txt\"\n",
		"bad module":      "[[domain]]\nname = \"A\"\nmodule = \"A-B\"\nsource = \"A.lean\"\n",
		"bad name":        "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nsafety = [\"x y\"]\n",
		"abstraction":     "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nabstraction = [\"a\"]\n",
		"trust string":    "[trust]\nrun_project_lean = \"yes\"\n",
		"trust unknown":   "[trust]\nrun_anything = true\n",
		"multi-line arr":  "[[domain]]\nsafety = [\n",
		"int array":       "[[domain]]\nsafety = [1]\n",
		"other table":     "[[project]]\n",
		"dup key":         "[[domain]]\nname = \"A\"\nname = \"B\"\n",
		"bool elsewhere":  "[project]\nentry = true\n",
		// ADR-0065
		"legacy schema without schemas": "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nlegacy_event_schema = 1\n",
		"legacy schema 0":               "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nevent_schemas = [\"A.E\"]\nlegacy_event_schema = 0\n",
		"legacy schema past the last":   "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nevent_schemas = [\"A.E\", \"A.E2\"]\nlegacy_event_schema = 3\n",
		"legacy schema string":          "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nevent_schemas = [\"A.E\"]\nlegacy_event_schema = \"1\"\n",
	}
	for name, in := range bad {
		if _, err := Parse([]byte(in)); !errors.Is(err, ErrConfig) {
			t.Errorf("%s: expected ErrConfig, got %v", name, err)
		}
	}
}

// init without --compiler-dir must not pin a directory (ADR-0039).
func TestParseTemplateUnpinned(t *testing.T) {
	c, err := Parse([]byte(Template("Domain.Order", "")))
	if err != nil || c.CompilerDir != "" {
		t.Fatalf("%+v %v", c, err)
	}
}

// ADR-0048: projections are triples (read model, initial, apply) and queries
// pairs (read model, function) of a [[domain]].
func TestProjectionsAndQueries(t *testing.T) {
	base := "schema_version = 1\n[project]\nroot = \".\"\nentry = \"D\"\n[compiler]\nverification = \"strict\"\n[output]\ntarget = \"typescript\"\ndir = \"generated\"\n" +
		"[trust]\nrun_project_lean = true\n[[domain]]\nname = \"D\"\nmodule = \"D\"\nsource = \"spec/D.lean\"\nsafety = [\"D.t\"]\n"
	load := func(extra string) (Config, error) { return Parse([]byte(base + extra)) }
	c, err := load("projections = [\"billing\", \"D.init\", \"D.step\", \"total\", \"D.zero\", \"D.add\"]\nqueries = [\"billing\", \"D.net\", \"total\", \"D.plus\"]\n")
	if err != nil {
		t.Fatal(err)
	}
	d := c.Domains[0]
	if len(d.Projections) != 6 || len(d.Queries) != 4 || d.Projections[4] != "D.zero" || d.Queries[3] != "D.plus" {
		t.Errorf("parsed: %+v", d)
	}
	for _, bad := range []string{
		"projections = [\"billing\", \"D.init\"]\n",                                             // not a triple
		"projections = [\"Billing\", \"D.init\", \"D.step\"]\n",                                 // name must start lower-case
		"projections = [\"a\", \"D.i\", \"D.s\", \"a\", \"D.i\", \"D.s\"]\n",                    // duplicate read model
		"projections = [\"billing\", \"D.init\", \"not a name\"]\n",                             // not a Lean name
		"projections = [\"billing\", \"D.init\", \"D.step\"]\nqueries = [\"billing\"]\n",        // not a pair
		"projections = [\"billing\", \"D.init\", \"D.step\"]\nqueries = [\"other\", \"D.q\"]\n", // unknown read model
		"queries = [\"billing\", \"D.q\"]\n",                                                    // no projections
	} {
		if _, err := load(bad); !errors.Is(err, ErrConfig) {
			t.Errorf("accepted %q: %v", bad, err)
		}
	}
}

// ADR-0067 stage 3d: [[saga]] tables, after the domains they use.
func TestParseSaga(t *testing.T) {
	in := `[trust]
run_project_lean = true
[[domain]]
name = "Stock"
module = "Stock"
source = "spec/Stock.lean"
[[saga]]
name = "Shop"
module = "Shop"
source = "spec/Shop.lean"
safety = ["Shop.extra"]
ir_decls = ["Shop.initial", "Shop.react"]
terminates = "Shop.terminates"
compensates = "Shop.compensates"
compensation_accepted = ["release", "Shop.release_accepted"]
net_effect = ["stock", "Shop.stock_kept"]
`
	c, err := Parse([]byte(in))
	if err != nil {
		t.Fatal(err)
	}
	if len(c.Domains) != 2 || c.Domains[0].Saga || !c.Domains[1].Saga {
		t.Fatalf("%+v", c.Domains)
	}
	d, _ := c.FindDomain("Shop")
	want := []string{"saga.terminates", "Shop.terminates", "saga.compensates", "Shop.compensates",
		"saga.compensation_accepted.release", "Shop.release_accepted", "saga.net_effect.stock", "Shop.stock_kept"}
	if strings.Join(d.SagaObligations, " ") != strings.Join(want, " ") || len(d.IRDecls) != 2 || len(d.Safety) != 1 {
		t.Fatalf("%+v", d)
	}
	head := "[[saga]]\nname = \"S\"\nmodule = \"S\"\nsource = \"S.lean\"\n"
	full := "terminates = \"S.t\"\ncompensates = \"S.c\"\n"
	bad := map[string]string{
		"no compensation_accepted": head + full,
		"no terminates":            head + "compensates = \"S.c\"\ncompensation_accepted = [\"r\", \"S.r\"]\n",
		"odd pairs":                head + full + "compensation_accepted = [\"r\"]\n",
		"bad obligation name":      head + full + "compensation_accepted = [\"R-1\", \"S.r\"]\n",
		"dup obligation name":      head + full + "compensation_accepted = [\"r\", \"S.r\", \"r\", \"S.q\"]\n",
		"bad theorem":              head + full + "compensation_accepted = [\"r\", \"x y\"]\n",
		"domain key in saga":       head + full + "compensation_accepted = [\"r\", \"S.r\"]\ndata_decider = true\n",
		"saga key in domain":       "[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nterminates = \"A.t\"\n",
		"bare brackets":            "[[\n",
	}
	for name, in := range bad {
		if _, err := Parse([]byte(in)); !errors.Is(err, ErrConfig) {
			t.Errorf("%s: expected ErrConfig, got %v", name, err)
		}
	}
}

// ADR-0065: the event schema of the events stored without one.
func TestLegacyEventSchema(t *testing.T) {
	c, err := Parse([]byte("[[domain]]\nname = \"A\"\nmodule = \"A\"\nsource = \"A.lean\"\nevent_schemas = [\"A.E\", \"A.E2\"]\nlegacy_event_schema = 2\n[[domain]]\nname = \"B\"\nmodule = \"B\"\nsource = \"B.lean\"\n"))
	if err != nil {
		t.Fatal(err)
	}
	if a, _ := c.FindDomain("A"); a.LegacyEventSchema == nil || *a.LegacyEventSchema != 2 {
		t.Fatalf("%+v", a)
	}
	if b, _ := c.FindDomain("B"); b.LegacyEventSchema != nil {
		t.Fatalf("%+v", b)
	}
}
