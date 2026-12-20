package approval_test

import (
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"facadejson/approval"
)

// #163: façade JSON codecs (e2e harness, copied next to the generated
// package). Every testgen case of decide / evolve / replay, decoded into the named
// types, run through the façade and encoded back, equals the Lean result.
func TestFixturesThroughFacade(t *testing.T) {
	path := filepath.Join("..", "fixtures", "approval.fixtures.json")
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var fx struct {
		Cases []struct {
			Fn       string          `json:"fn"`
			Arg      json.RawMessage `json:"arg"`
			Expected json.RawMessage `json:"expected"`
		} `json:"cases"`
	}
	if err := json.Unmarshal(raw, &fx); err != nil {
		t.Fatal(err)
	}
	same := func(got any, want json.RawMessage) bool {
		var w, g any
		json.Unmarshal(want, &w)
		b, _ := json.Marshal(got)
		json.Unmarshal(b, &g)
		return reflect.DeepEqual(g, w)
	}
	count := map[string]int{}
	for i, c := range fx.Cases {
		var arg any
		json.Unmarshal(c.Arg, &arg)
		var got any
		switch c.Fn {
		case "Approval_decide":
			pair := arg.([]any)
			s, err1 := approval.DecodeState(pair[0])
			cmd, err2 := approval.DecodeCommand(pair[1])
			if err1 != nil || err2 != nil {
				t.Fatalf("case %d: decode: %v %v", i, err1, err2)
			}
			r := approval.Decide(s, cmd)
			if r.Ok {
				evs := []any{}
				for _, e := range r.V {
					evs = append(evs, approval.EncodeEvent(e))
				}
				got = map[string]any{"_tag": "Ok", "value": evs}
			} else {
				got = map[string]any{"_tag": "Error", "error": approval.EncodeError(r.Err)}
			}
		case "Approval_evolve":
			pair := arg.([]any)
			s, err1 := approval.DecodeState(pair[0])
			e, err2 := approval.DecodeEvent(pair[1])
			if err1 != nil || err2 != nil {
				t.Fatalf("case %d: decode: %v %v", i, err1, err2)
			}
			got = approval.EncodeState(approval.Evolve(s, e))
		case "Approval_replay":
			var h []approval.Event
			for _, j := range arg.([]any) {
				e, err := approval.DecodeEvent(j)
				if err != nil {
					t.Fatalf("case %d: decode: %v", i, err)
				}
				h = append(h, e)
			}
			got = approval.EncodeState(approval.Replay(h))
		default:
			continue
		}
		count[c.Fn]++
		if !same(got, c.Expected) {
			b, _ := json.Marshal(got)
			t.Errorf("case %d %s:\n got  %s\n want %s", i, c.Fn, b, c.Expected)
		}
	}
	for _, f := range []string{"Approval_decide", "Approval_evolve", "Approval_replay"} {
		if count[f] == 0 {
			t.Errorf("no %s cases", f)
		}
	}
	t.Logf("%v", count)
}

// Malformed JSON is rejected by the decoders.
func TestDecodeRejectsMalformed(t *testing.T) {
	for _, src := range []string{
		`{"_tag":"Inl","value":{"id":{"$nat":"1"},"applicant":{"$nat":"2"},"amount":{"$nat":"3"},"extra":1}}`,
		`{"_tag":"Inl","value":{"id":{"$nat":"-1"},"applicant":{"$nat":"2"},"amount":{"$nat":"3"}}}`,
		`{"_tag":"Unknown","value":{}}`,
	} {
		var j any
		json.Unmarshal([]byte(src), &j)
		if _, err := approval.DecodeEvent(j); err == nil {
			t.Errorf("accepted %s", src)
		}
	}
	// and a round trip through bytes, as an event store would persist it
	e := approval.EventApproved{Id: big.NewInt(7), Approver: big.NewInt(9)}
	b, _ := json.Marshal(approval.EncodeEvent(e))
	var j any
	json.Unmarshal(b, &j)
	back, err := approval.DecodeEvent(j)
	if err != nil || !reflect.DeepEqual(back, approval.Event(e)) {
		t.Errorf("round trip: %s -> %#v %v", b, back, err)
	}
}
