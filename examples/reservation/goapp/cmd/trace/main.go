// Command trace prints the cross-language trace (see app/test/trace.ts).
package main

import (
	"encoding/json"
	"fmt"

	app "reservationapp"
	"reservationapp/reservation"
)

func main() {
	r := app.NewRng(app.Seed)
	var walks []any
	for walk := 0; walk < app.Walks; walk++ {
		var hist []reservation.Event
		var steps []any
		for step := 0; step < app.Steps; step++ {
			d := app.NextDraw(r)
			res := reservation.Decide(reservation.Replay(hist), d.Command())
			outcome := "ok"
			if res.Ok {
				hist = append(hist, res.V...)
			} else {
				outcome = string(res.Err)
			}
			steps = append(steps, d.Trace(outcome))
		}
		walks = append(walks, map[string]any{"steps": steps, "state": reservation.EncodeState(reservation.Replay(hist))})
	}
	b, err := json.Marshal(walks)
	if err != nil {
		panic(err)
	}
	fmt.Println(string(b))
}
