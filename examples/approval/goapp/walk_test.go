package app

import (
	"math/big"
	"testing"

	"approvalapp/approval"
)

// Rng is mulberry32 (32-bit integer arithmetic), the same generator and
// seed as the TS and Rust apps, so all three see the same command sequence.
type Rng struct{ s uint32 }

func (r *Rng) Next(k int) int {
	r.s += 0x6d2b79f5
	t := r.s
	t = (t ^ (t >> 15)) * (1 | t)
	t = (t + (t^(t>>7))*(61|t)) ^ t
	return int((t ^ (t >> 14)) % uint32(k))
}

var amounts = []int64{0, 1, 99999, 100000, 250000}

// NextCommand draws one command (shared shape with the TS and Rust walks).
func NextCommand(r *Rng) approval.Command {
	id, who, amount := int64(r.Next(4)), int64(r.Next(4)), amounts[r.Next(len(amounts))]
	cs := []approval.Command{submit(id, who, amount), approve(id, who), approve(id, who), sendBack(id),
		resubmit(id, amount), withdraw(id), finalize(id), finalize(id)}
	return cs[r.Next(len(cs))]
}

func kindOf(c approval.Command) string {
	switch c.(type) {
	case approval.CommandSubmit:
		return "submit"
	case approval.CommandApprove:
		return "approve"
	case approval.CommandSendBack:
		return "sendBack"
	case approval.CommandResubmit:
		return "resubmit"
	case approval.CommandWithdraw:
		return "withdraw"
	default:
		return "finalize"
	}
}

func required(amount *big.Int) int {
	if amount.Cmp(big.NewInt(100000)) < 0 {
		return 1
	}
	return 2
}

func TestRandomWalks(t *testing.T) {
	r := &Rng{s: 20261220}
	accepted := map[string]int{}
	for walk := 0; walk < 200; walk++ {
		var hist []approval.Event
		for step := 0; step < 40; step++ {
			c := NextCommand(r)
			d := approval.Decide(approval.Replay(hist), c)
			if d.Ok {
				hist = append(hist, d.V...)
				accepted[kindOf(c)]++
			}
			st := approval.Replay(hist)
			ids := map[string]bool{}
			for _, q := range st.Requests {
				if ids[q.Id.String()] {
					t.Fatalf("duplicate id %s", q.Id)
				}
				ids[q.Id.String()] = true
				seen := map[string]bool{}
				for _, a := range q.Approvals {
					if seen[a.String()] {
						t.Fatalf("double approval %#v", q)
					}
					seen[a.String()] = true
					if a.Cmp(q.Applicant) == 0 {
						t.Fatalf("self approval %#v", q)
					}
				}
				if q.Status == approval.StatusFinalized && len(q.Approvals) < required(q.Amount) {
					t.Fatalf("finalized without quorum %#v", q)
				}
				if q.Status == approval.StatusReturned && len(q.Approvals) != 0 {
					t.Fatalf("returned request holds approvals %#v", q)
				}
			}
		}
	}
	for _, k := range []string{"submit", "approve", "sendBack", "resubmit", "withdraw", "finalize"} {
		if accepted[k] < 20 {
			t.Errorf("%s accepted %d times", k, accepted[k])
		}
	}
	t.Logf("accepted: %v", accepted)
}
