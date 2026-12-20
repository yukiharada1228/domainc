// Command trace prints the cross-language trace (see app/test/trace.ts).
package main

import (
	"encoding/json"
	"fmt"
	"math/big"

	"approvalapp/approval"
)

type rng struct{ s uint32 }

func (r *rng) next(k int) int {
	r.s += 0x6d2b79f5
	t := r.s
	t = (t ^ (t >> 15)) * (1 | t)
	t = (t + (t^(t>>7))*(61|t)) ^ t
	return int((t ^ (t >> 14)) % uint32(k))
}

func main() {
	r := &rng{s: 20261220}
	n := func(x int) *big.Int { return big.NewInt(int64(x)) }
	amounts := []int{0, 1, 99999, 100000, 250000}
	kinds := []string{"submit", "approve", "approve", "sendBack", "resubmit", "withdraw", "finalize", "finalize"}
	var walks []any
	for walk := 0; walk < 200; walk++ {
		var hist []approval.Event
		var steps []any
		for step := 0; step < 40; step++ {
			id, who, amount, k := r.next(4), r.next(4), amounts[r.next(len(amounts))], r.next(len(kinds))
			var c approval.Command
			switch kinds[k] {
			case "submit":
				c = approval.CommandSubmit{Id: n(id), Applicant: n(who), Amount: n(amount)}
			case "approve":
				c = approval.CommandApprove{Id: n(id), Approver: n(who)}
			case "sendBack":
				c = approval.CommandSendBack{Id: n(id)}
			case "resubmit":
				c = approval.CommandResubmit{Id: n(id), Amount: n(amount)}
			case "withdraw":
				c = approval.CommandWithdraw{Id: n(id)}
			default:
				c = approval.CommandFinalize{Id: n(id)}
			}
			d := approval.Decide(approval.Replay(hist), c)
			outcome := "ok"
			if d.Ok {
				hist = append(hist, d.V...)
			} else {
				outcome = string(d.Err)
			}
			steps = append(steps, []any{kinds[k], id, who, amount, outcome})
		}
		walks = append(walks, map[string]any{"steps": steps, "state": approval.EncodeState(approval.Replay(hist))})
	}
	b, err := json.Marshal(walks)
	if err != nil {
		panic(err)
	}
	fmt.Println(string(b))
}
