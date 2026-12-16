package protocol

import (
	"errors"
	"testing"
)

const okLine = `{"version":1,"id":"r","status":"ok","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[{"id":"o","status":"proved","decl":"d","statement":"s","axioms":[]}],"artifacts":[],"result":null}`

func TestDecodeOK(t *testing.T) {
	r, err := DecodeResponse([]byte(okLine+"\n"), "r")
	if err != nil || r.Status != StatusOK || r.Verification.Model != "verified" {
		t.Fatalf("got %+v, %v", r, err)
	}
}

func TestDecodeRejects(t *testing.T) {
	cases := map[string]string{
		"empty":                   "",
		"extra line":              "log\n" + okLine,
		"trailing":                okLine + " {}",
		"bad json":                "{",
		"wrong id":                `{"version":1,"id":"x","status":"ok","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
		"version":                 `{"version":2,"id":"r","status":"ok","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
		"status":                  `{"version":1,"id":"r","status":"great","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
		"verif value":             `{"version":1,"id":"r","status":"ok","diagnostics":[],"verification":{"model":"yes","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
		"unknown fld":             `{"version":1,"id":"r","status":"ok","x":1,"diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
		"missing arr":             `{"version":1,"id":"r","status":"ok","verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
		"err w/ arts":             `{"version":1,"id":"r","status":"proof_failed","diagnostics":[{"code":"c","severity":"error","message":"m"}],"verification":{"model":"not_verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[{"path":"a.ts"}],"result":null}`,
		"verified no obligations": `{"version":1,"id":"r","status":"ok","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
		"verified w/ rejected":    `{"version":1,"id":"r","status":"ok","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[{"id":"o","status":"rejected","decl":"d","statement":"s","axioms":[]}],"artifacts":[],"result":null}`,
		"bad obligation status":   `{"version":1,"id":"r","status":"ok","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[{"id":"o","status":"maybe","decl":"d","statement":"s","axioms":[]}],"artifacts":[],"result":null}`,
		"worker sha256":           `{"version":1,"id":"r","status":"ok","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[{"id":"o","status":"proved","decl":"d","statement":"s","axioms":[]}],"artifacts":[{"path":"a.ts","sha256":"00"}],"result":null}`,
		"protocol_error other id": `{"version":1,"id":"zzz","status":"protocol_error","diagnostics":[{"code":"c","severity":"error","message":"m"}],"verification":{"model":"not_verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
		"err no diag":             `{"version":1,"id":"r","status":"proof_failed","diagnostics":[],"verification":{"model":"not_verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[],"artifacts":[],"result":null}`,
	}
	for name, in := range cases {
		if _, err := DecodeResponse([]byte(in), "r"); !errors.Is(err, ErrProtocol) {
			t.Errorf("%s: want protocol error, got %v", name, err)
		}
	}
}

func TestVerifiedButUnsupportedIsValid(t *testing.T) {
	in := `{"version":1,"id":"r","status":"unsupported","diagnostics":[{"code":"E_UNSUPPORTED_SYNTAX","severity":"error","message":"m","file":"M","line":5,"column":0}],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[{"id":"o","status":"proved","decl":"d","statement":"s","axioms":[]}],"artifacts":[],"result":null}`
	if _, err := DecodeResponse([]byte(in), "r"); err != nil {
		t.Fatal(err)
	}
}

func TestVerifiedWithExplorationOutcomes(t *testing.T) {
	base := `"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"obligations":[{"id":"o","status":"proved","decl":"d","statement":"s","axioms":[]}],"artifacts":[],"result":null}`
	ok := []string{
		`{"version":1,"id":"r","status":"inconclusive","diagnostics":[{"code":"W_INCONCLUSIVE","severity":"error","message":"m"}],` + base,
		`{"version":1,"id":"r","status":"proof_failed","diagnostics":[{"code":"E_COUNTEREXAMPLE","severity":"error","message":"m"}],` + base,
	}
	for _, in := range ok {
		if _, err := DecodeResponse([]byte(in), "r"); err != nil {
			t.Errorf("%v", err)
		}
	}
	bad := `{"version":1,"id":"r","status":"proof_failed","diagnostics":[{"code":"E_PROOF_AXIOM","severity":"error","message":"m"}],` + base
	if _, err := DecodeResponse([]byte(bad), "r"); err == nil {
		t.Error("verified + proof failure without counterexample must be a protocol error")
	}
}

func TestExitCodes(t *testing.T) {
	want := map[string]int{StatusOK: 0, StatusInputError: 1, StatusProofFailed: 2, StatusUnsupported: 3,
		StatusProtocolError: 4, StatusInconclusive: 5, StatusInternalError: 6, "???": 6}
	for s, c := range want {
		if got := ExitCode(s); got != c {
			t.Errorf("%s: got %d want %d", s, got, c)
		}
	}
}
