// Package protocol defines the domainc worker protocol v1 (Go side).
//
// protocol/v1.schema.json is normative. The Go side only transports these
// values; it never re-derives verification results.
package protocol

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
)

// Version is the protocol version spoken by this CLI.
const Version = 1

type Request struct {
	Version int            `json:"version"`
	ID      string         `json:"id"`
	Method  string         `json:"method"`
	Params  map[string]any `json:"params"`
}

type Diagnostic struct {
	Code         string `json:"code"`
	Severity     string `json:"severity"`
	Message      string `json:"message"`
	File         string `json:"file,omitempty"`
	Line         *int   `json:"line,omitempty"`
	Column       *int   `json:"column,omitempty"`
	ObligationID string `json:"obligationId,omitempty"`
}

type Verification struct {
	Model    string `json:"model"`
	IR       string `json:"ir"`
	Backend  string `json:"backend"`
	Emission string `json:"emission"`
}

type Obligation struct {
	ID        string   `json:"id"`
	Status    string   `json:"status"`
	Decl      string   `json:"decl"`
	Statement string   `json:"statement"`
	Axioms    []string `json:"axioms"`
}

type Artifact struct {
	Path   string `json:"path"`
	SHA256 string `json:"sha256,omitempty"`
}

type Response struct {
	Version      int             `json:"version"`
	ID           string          `json:"id"`
	Status       string          `json:"status"`
	Diagnostics  []Diagnostic    `json:"diagnostics"`
	Verification Verification    `json:"verification"`
	Obligations  []Obligation    `json:"obligations"`
	Artifacts    []Artifact      `json:"artifacts"`
	Result       json.RawMessage `json:"result"`
	// Timings are phase and per-definition durations, present only when the
	// request asked for them (#184; never written to the manifest).
	Timings []Timing `json:"timings,omitempty"`
	// TVCache reports the translation-validation cache (#211, ADR-0043),
	// present only when the request carried a "tvCache" parameter.
	TVCache *TVCacheReport `json:"tvCache,omitempty"`
}

// TVCacheReport: status "hit" (the stored validation source was exactly the
// one generated now, elaboration skipped) or "miss" (validated now; Source is
// the validated text when validation succeeded).
type TVCacheReport struct {
	Status string `json:"status"`
	Source string `json:"source,omitempty"`
	// Reason says why cached proofs were not used (#217).
	Reason string `json:"reason,omitempty"`
}

// Timing is one measured phase of a worker request.
type Timing struct {
	Name string `json:"name"`
	Ms   int64  `json:"ms"`
}

// Status values reported by the worker.
const (
	StatusOK            = "ok"
	StatusInputError    = "input_error"
	StatusProofFailed   = "proof_failed"
	StatusUnsupported   = "unsupported"
	StatusProtocolError = "protocol_error"
	StatusInconclusive  = "inconclusive"
	StatusInternalError = "internal_error"
)

var validStatus = map[string]bool{
	StatusOK: true, StatusInputError: true, StatusProofFailed: true, StatusUnsupported: true,
	StatusProtocolError: true, StatusInconclusive: true, StatusInternalError: true,
}

var validObligation = map[string]bool{"proved": true, "rejected": true, "missing": true}

var validVerification = map[string]bool{"verified": true, "not_verified": true}

// ErrProtocol marks a malformed or unexpected worker output.
var ErrProtocol = errors.New("protocol error")

func protoErr(format string, a ...any) error {
	return fmt.Errorf("%w: %s", ErrProtocol, fmt.Sprintf(format, a...))
}

// DecodeResponse parses the worker's complete stdout. It must contain exactly
// one JSON object (optionally followed by a single trailing newline); any
// other text on stdout is a protocol error.
func DecodeResponse(stdout []byte, wantID string) (*Response, error) {
	body := bytes.TrimSuffix(stdout, []byte("\n"))
	if len(body) == 0 {
		return nil, protoErr("empty stdout")
	}
	if bytes.ContainsAny(body, "\n") {
		return nil, protoErr("stdout must contain exactly one JSON line")
	}
	dec := json.NewDecoder(bytes.NewReader(body))
	dec.DisallowUnknownFields()
	var r Response
	if err := dec.Decode(&r); err != nil {
		return nil, protoErr("invalid response JSON: %v", err)
	}
	if dec.More() {
		return nil, protoErr("trailing data after response")
	}
	if r.Version != Version {
		return nil, protoErr("unsupported protocol version %d", r.Version)
	}
	// A worker that could not parse the request cannot know its id; it must
	// then report an empty id. Any other mismatch is a protocol error.
	if r.ID != wantID && !(r.Status == StatusProtocolError && r.ID == "") {
		return nil, protoErr("response id %q does not match request id %q", r.ID, wantID)
	}
	if !validStatus[r.Status] {
		return nil, protoErr("unknown status %q", r.Status)
	}
	v := r.Verification
	for _, s := range []string{v.Model, v.IR, v.Backend, v.Emission} {
		if !validVerification[s] {
			return nil, protoErr("invalid verification value %q", s)
		}
	}
	if r.Diagnostics == nil || r.Obligations == nil || r.Artifacts == nil {
		return nil, protoErr("diagnostics, obligations and artifacts are required arrays")
	}
	for _, o := range r.Obligations {
		if !validObligation[o.Status] {
			return nil, protoErr("invalid obligation status %q", o.Status)
		}
		if r.Verification.Model == "verified" && o.Status != "proved" {
			return nil, protoErr("model reported verified but obligation %q is %s", o.ID, o.Status)
		}
	}
	for _, a := range r.Artifacts {
		if a.SHA256 != "" {
			return nil, protoErr("worker must not report sha256 (computed by the CLI)")
		}
	}
	if r.Verification.Model == "verified" && len(r.Obligations) == 0 {
		return nil, protoErr("model reported verified without any obligations")
	}
	// A verified model may still use unsupported syntax in its pure logic
	// (lowering rejected); any other non-ok status contradicts "verified".
	// Exploration (bounded model checking) is independent of the proofs: a
	// verified model may still have an inconclusive search or a
	// counterexample to its invariant checker (E_COUNTEREXAMPLE).
	hasCounterexample := false
	for _, d := range r.Diagnostics {
		if d.Code == "E_COUNTEREXAMPLE" {
			hasCounterexample = true
		}
	}
	if r.Verification.Model == "verified" && r.Status != StatusOK && r.Status != StatusUnsupported &&
		r.Status != StatusInconclusive && !(r.Status == StatusProofFailed && hasCounterexample) {
		return nil, protoErr("model reported verified with status %q", r.Status)
	}
	if r.Status != StatusOK && len(r.Artifacts) != 0 {
		return nil, protoErr("non-ok response must not report artifacts")
	}
	if r.Status != StatusOK && len(r.Diagnostics) == 0 {
		return nil, protoErr("non-ok response must carry at least one diagnostic")
	}
	return &r, nil
}

// Exit codes (plan §11).
const (
	ExitOK           = 0
	ExitInput        = 1
	ExitProof        = 2
	ExitUnsupported  = 3
	ExitToolchain    = 4
	ExitInconclusive = 5
	ExitInternal     = 6
)

// ExitCode maps a worker status to a CLI exit code.
func ExitCode(status string) int {
	switch status {
	case StatusOK:
		return ExitOK
	case StatusInputError:
		return ExitInput
	case StatusProofFailed:
		return ExitProof
	case StatusUnsupported:
		return ExitUnsupported
	case StatusProtocolError:
		return ExitToolchain
	case StatusInconclusive:
		return ExitInconclusive
	default:
		return ExitInternal
	}
}
