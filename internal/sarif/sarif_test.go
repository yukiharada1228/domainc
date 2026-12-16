package sarif

import (
	"encoding/json"
	"testing"

	"github.com/yukiharada1228/domainc/internal/protocol"
)

func TestRender(t *testing.T) {
	line, col := 9, 2
	r := &protocol.Response{Diagnostics: []protocol.Diagnostic{
		{Code: "E_PROOF_FAILED", Severity: "error", Message: "unsolved goals", File: "../tests/fixtures/verify/BrokenProof.lean", Line: &line, Column: &col, ObligationID: "safety.X"},
		{Code: "E_UNSUPPORTED_SYNTAX", Severity: "error", Message: "recursion", File: "Tests.Fixtures.RecursiveOrder", Line: &line},
		{Code: "I_TRIVIAL_INVARIANT", Severity: "info", Message: "m"},
	}}
	b, err := Render(r, "0.1.0")
	if err != nil {
		t.Fatal(err)
	}
	var l struct {
		Version string
		Runs    []struct {
			Results []struct {
				RuleID    string
				Level     string
				Locations []struct {
					PhysicalLocation struct {
						ArtifactLocation struct{ URI string }
						Region           *struct{ StartLine, StartColumn int }
					}
				}
				Properties map[string]string
			}
		}
	}
	if err := json.Unmarshal(b, &l); err != nil {
		t.Fatal(err)
	}
	rs := l.Runs[0].Results
	if l.Version != "2.1.0" || len(rs) != 3 {
		t.Fatalf("%s", b)
	}
	p := rs[0].Locations[0].PhysicalLocation
	if p.ArtifactLocation.URI != "../tests/fixtures/verify/BrokenProof.lean" || p.Region.StartLine != 9 || p.Region.StartColumn != 3 || rs[0].Properties["obligationId"] != "safety.X" {
		t.Errorf("%+v", rs[0])
	}
	if rs[1].Locations[0].PhysicalLocation.ArtifactLocation.URI != "Tests/Fixtures/RecursiveOrder.lean" {
		t.Errorf("module mapping: %+v", rs[1])
	}
	if rs[2].Level != "note" || len(rs[2].Locations) != 0 {
		t.Errorf("%+v", rs[2])
	}
}
