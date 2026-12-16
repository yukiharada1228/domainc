// Package sarif renders worker diagnostics as SARIF 2.1.0 so editors (VS
// Code SARIF Viewer) and code-scanning tools can show them at the source
// position. Formatting only: no verification decision is made here.
package sarif

import (
	"encoding/json"
	"path/filepath"
	"strings"

	"github.com/yukiharada1228/domainc/internal/protocol"
)

type log struct {
	Version string `json:"version"`
	Schema  string `json:"$schema"`
	Runs    []run  `json:"runs"`
}

type run struct {
	Tool    tool     `json:"tool"`
	Results []result `json:"results"`
}

type tool struct {
	Driver driver `json:"driver"`
}

type driver struct {
	Name           string `json:"name"`
	Version        string `json:"version"`
	InformationURI string `json:"informationUri"`
}

type result struct {
	RuleID     string            `json:"ruleId"`
	Level      string            `json:"level"`
	Message    message           `json:"message"`
	Locations  []location        `json:"locations,omitempty"`
	Properties map[string]string `json:"properties,omitempty"`
}

type message struct {
	Text string `json:"text"`
}

type location struct {
	PhysicalLocation physical `json:"physicalLocation"`
}

type physical struct {
	ArtifactLocation artifact `json:"artifactLocation"`
	Region           *region  `json:"region,omitempty"`
}

type artifact struct {
	URI string `json:"uri"`
}

type region struct {
	StartLine   int `json:"startLine"`
	StartColumn int `json:"startColumn,omitempty"`
}

func level(sev string) string {
	switch sev {
	case "error":
		return "error"
	case "warning":
		return "warning"
	default:
		return "note"
	}
}

// uri normalises a worker file reference to a relative, forward-slash URI.
// Module names (e.g. "Tests.Fixtures.RecursiveOrder") are mapped to paths.
func uri(file string) string {
	f := filepath.ToSlash(file)
	if !strings.Contains(f, "/") && !strings.HasSuffix(f, ".lean") && strings.Contains(f, ".") {
		f = strings.ReplaceAll(f, ".", "/") + ".lean"
	}
	return strings.TrimPrefix(f, "./")
}

// Render converts a worker response into a SARIF log.
func Render(r *protocol.Response, cliVersion string) ([]byte, error) {
	res := []result{}
	for _, d := range r.Diagnostics {
		x := result{RuleID: d.Code, Level: level(d.Severity), Message: message{Text: d.Message}}
		if d.ObligationID != "" {
			x.Properties = map[string]string{"obligationId": d.ObligationID}
		}
		if d.File != "" {
			loc := location{PhysicalLocation: physical{ArtifactLocation: artifact{URI: uri(d.File)}}}
			if d.Line != nil && *d.Line > 0 {
				col := 0
				if d.Column != nil {
					col = *d.Column + 1 // SARIF columns are 1-based; Lean's are 0-based
				}
				loc.PhysicalLocation.Region = &region{StartLine: *d.Line, StartColumn: col}
			}
			x.Locations = []location{loc}
		}
		res = append(res, x)
	}
	l := log{Version: "2.1.0", Schema: "https://json.schemastore.org/sarif-2.1.0.json",
		Runs: []run{{Tool: tool{Driver: driver{Name: "domainc", Version: cliVersion,
			InformationURI: "https://github.com/yukiharada1228/domainc"}}, Results: res}}}
	return json.MarshalIndent(l, "", "  ")
}
