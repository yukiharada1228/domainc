package app

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"reservationapp/reservation"
)

// Every testgen case of decide / evolve / replay, decoded into the named
// types, run through the façade and encoded back, equals the Lean result.
func TestFixturesThroughFacade(t *testing.T) {
	path := os.Getenv("RESERVATION_FIXTURES")
	if path == "" {
		path = filepath.Join("..", "fixtures", "reservation.fixtures.json")
	}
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
		case "Reservation_decide":
			pair := arg.([]any)
			s, err1 := reservation.DecodeState(pair[0])
			cmd, err2 := reservation.DecodeCommand(pair[1])
			if err1 != nil || err2 != nil {
				t.Fatalf("case %d: decode: %v %v", i, err1, err2)
			}
			r := reservation.Decide(s, cmd)
			if r.Ok {
				evs := []any{}
				for _, e := range r.V {
					evs = append(evs, reservation.EncodeEvent(e))
				}
				got = map[string]any{"_tag": "Ok", "value": evs}
			} else {
				got = map[string]any{"_tag": "Error", "error": reservation.EncodeError(r.Err)}
			}
		case "Reservation_evolve":
			pair := arg.([]any)
			s, err1 := reservation.DecodeState(pair[0])
			e, err2 := reservation.DecodeEvent(pair[1])
			if err1 != nil || err2 != nil {
				t.Fatalf("case %d: decode: %v %v", i, err1, err2)
			}
			got = reservation.EncodeState(reservation.Evolve(s, e))
		case "Reservation_replay":
			var h []reservation.Event
			for _, j := range arg.([]any) {
				e, err := reservation.DecodeEvent(j)
				if err != nil {
					t.Fatalf("case %d: decode: %v", i, err)
				}
				h = append(h, e)
			}
			got = reservation.EncodeState(reservation.Replay(h))
		default:
			continue
		}
		count[c.Fn]++
		if !same(got, c.Expected) {
			b, _ := json.Marshal(got)
			t.Errorf("case %d %s:\n got  %s\n want %s", i, c.Fn, b, c.Expected)
		}
	}
	for _, f := range []string{"Reservation_decide", "Reservation_evolve", "Reservation_replay"} {
		if count[f] == 0 {
			t.Errorf("no %s cases", f)
		}
	}
	t.Logf("%v", count)
}

// Malformed JSON is rejected by the decoders.
func TestDecodeRejectsMalformed(t *testing.T) {
	for _, src := range []string{
		`{"_tag":"Inl","value":{"sku":{"$nat":"1"},"stock":{"$nat":"2"},"extra":1}}`,
		`{"_tag":"Inl","value":{"sku":{"$nat":"-1"},"stock":{"$nat":"2"}}}`,
		`{"_tag":"Inr","value":{"_tag":"Inr","value":{"_tag":"Inl","value":{"id":{"$nat":"1"}}}}}`,
		`{"_tag":"Unknown","value":{}}`,
	} {
		var j any
		json.Unmarshal([]byte(src), &j)
		if _, err := reservation.DecodeEvent(j); err == nil {
			t.Errorf("accepted %s", src)
		}
	}
	// and a round trip through bytes, as an event store would persist it
	e := reservation.EventHeld{Id: n(7), Sku: n(1), Customer: n(9), Qty: n(2), Deadline: n(5)}
	b, _ := json.Marshal(reservation.EncodeEvent(e))
	var j any
	json.Unmarshal(b, &j)
	back, err := reservation.DecodeEvent(j)
	if err != nil || !reflect.DeepEqual(back, reservation.Event(e)) {
		t.Errorf("round trip: %s -> %#v %v", b, back, err)
	}
}
