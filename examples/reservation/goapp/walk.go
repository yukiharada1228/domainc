package app

import (
	"math/big"

	"reservationapp/reservation"
)

// The random walk shared with the TS (app/src/walk.ts) and Rust apps:
// mulberry32 (32-bit integer arithmetic), one seed, eight draws per step in a
// fixed order.
const (
	Seed  = 20261221
	Walks = 200
	Steps = 60
)

var (
	Kinds = []string{"addItem", "restock", "hold", "hold", "hold", "confirm", "confirm", "cancel", "expire", "fulfill", "fulfill", "tick"}
	qtys  = []int{0, 1, 2, 5}
	ttls  = []int{0, 1, 3}
	stock = []int{0, 4, 10}
)

// Rng is mulberry32.
type Rng struct{ s uint32 }

func NewRng(seed uint32) *Rng { return &Rng{s: seed} }

func (r *Rng) Next(k int) int {
	r.s += 0x6d2b79f5
	t := r.s
	t = (t ^ (t >> 15)) * (1 | t)
	t = (t + (t^(t>>7))*(61|t)) ^ t
	return int((t ^ (t >> 14)) % uint32(k))
}

// Draw is one step's draws, in trace order.
type Draw struct {
	Kind                             string
	Sku, Id, Who, Qty, Ttl, Stock, N int
}

func NextDraw(r *Rng) Draw {
	d := Draw{Sku: r.Next(3), Id: r.Next(6), Who: r.Next(3)}
	d.Qty = qtys[r.Next(len(qtys))]
	d.Ttl = ttls[r.Next(len(ttls))]
	d.Stock = stock[r.Next(len(stock))]
	d.N = r.Next(3)
	d.Kind = Kinds[r.Next(len(Kinds))]
	return d
}

func n(x int) *big.Int { return big.NewInt(int64(x)) }

// Command builds the drawn command.
func (d Draw) Command() reservation.Command {
	switch d.Kind {
	case "addItem":
		return reservation.CommandAddItem{Sku: n(d.Sku), Stock: n(d.Stock)}
	case "restock":
		return reservation.CommandRestock{Sku: n(d.Sku), Qty: n(d.Qty)}
	case "hold":
		return reservation.CommandHold{Id: n(d.Id), Sku: n(d.Sku), Customer: n(d.Who), Qty: n(d.Qty), Ttl: n(d.Ttl)}
	case "confirm":
		return reservation.CommandConfirm{Id: n(d.Id)}
	case "cancel":
		return reservation.CommandCancel{Id: n(d.Id)}
	case "expire":
		return reservation.CommandExpire{Id: n(d.Id)}
	case "fulfill":
		return reservation.CommandFulfill{Id: n(d.Id)}
	default:
		return reservation.CommandTick{N: n(d.N)}
	}
}

// Trace lists the draws and the outcome, as the TS trace does.
func (d Draw) Trace(outcome string) []any {
	return []any{d.Kind, d.Sku, d.Id, d.Who, d.Qty, d.Ttl, d.Stock, d.N, outcome}
}
