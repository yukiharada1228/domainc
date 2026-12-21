package app

import (
	"errors"
	"math/big"
	"reflect"
	"testing"

	"reservationapp/reservation"
)

func addItem(sku, stock int) reservation.Command {
	return reservation.CommandAddItem{Sku: n(sku), Stock: n(stock)}
}
func restock(sku, qty int) reservation.Command {
	return reservation.CommandRestock{Sku: n(sku), Qty: n(qty)}
}
func hold(id, sku, customer, qty, ttl int) reservation.Command {
	return reservation.CommandHold{Id: n(id), Sku: n(sku), Customer: n(customer), Qty: n(qty), Ttl: n(ttl)}
}
func confirm(id int) reservation.Command { return reservation.CommandConfirm{Id: n(id)} }
func cancel(id int) reservation.Command  { return reservation.CommandCancel{Id: n(id)} }
func expire(id int) reservation.Command  { return reservation.CommandExpire{Id: n(id)} }
func fulfill(id int) reservation.Command { return reservation.CommandFulfill{Id: n(id)} }
func tick(k int) reservation.Command     { return reservation.CommandTick{N: n(k)} }

func must(t *testing.T, s *Service, c reservation.Command) Outcome {
	t.Helper()
	o, err := s.Handle("tokyo", c)
	if err != nil {
		t.Fatal(err)
	}
	if !o.OK {
		t.Fatalf("%#v refused: %s", c, o.Err)
	}
	return o
}

func refused(t *testing.T, s *Service, c reservation.Command, want reservation.Error) {
	t.Helper()
	o, err := s.Handle("tokyo", c)
	if err != nil {
		t.Fatal(err)
	}
	if o.OK || o.Err != want {
		t.Fatalf("%#v: got ok=%v err=%q, want %q", c, o.OK, o.Err, want)
	}
}

func item(s reservation.State, sku int) reservation.Item {
	for _, i := range s.Items {
		if i.Sku.Cmp(n(sku)) == 0 {
			return i
		}
	}
	return reservation.Item{}
}

func booking(s reservation.State, id int) reservation.Booking {
	for _, b := range s.Bookings {
		if b.Id.Cmp(n(id)) == 0 {
			return b
		}
	}
	return reservation.Booking{}
}

func sameItem(t *testing.T, got reservation.Item, stock, reserved int) {
	t.Helper()
	if got.Stock.Cmp(n(stock)) != 0 || got.Reserved.Cmp(n(reserved)) != 0 {
		t.Fatalf("item %v: stock %v reserved %v, want %d %d", got.Sku, got.Stock, got.Reserved, stock, reserved)
	}
}

func TestHoldConfirmFulfill(t *testing.T) {
	s := NewService()
	must(t, s, addItem(1, 10))
	o := must(t, s, hold(100, 1, 7, 4, 3))
	want := []reservation.Event{reservation.EventHeld{Id: n(100), Sku: n(1), Customer: n(7), Qty: n(4), Deadline: n(3)}}
	if !reflect.DeepEqual(o.Events, want) {
		t.Fatalf("held event: %#v", o.Events)
	}
	sameItem(t, item(s.State("tokyo"), 1), 10, 4)
	refused(t, s, fulfill(100), reservation.ErrorNotConfirmed)
	must(t, s, tick(2))
	must(t, s, confirm(100))
	refused(t, s, confirm(100), reservation.ErrorNotHeld)
	must(t, s, fulfill(100))
	sameItem(t, item(s.State("tokyo"), 1), 6, 0)
	if st := booking(s.State("tokyo"), 100).Status; st != reservation.StatusFulfilled {
		t.Fatalf("status %s", st)
	}
}

func TestNoOversellNoDoubleBooking(t *testing.T) {
	s := NewService()
	must(t, s, addItem(1, 5))
	must(t, s, hold(1, 1, 7, 3, 5))
	refused(t, s, hold(2, 1, 8, 3, 5), reservation.ErrorInsufficientStock)
	refused(t, s, hold(2, 1, 7, 1, 5), reservation.ErrorDoubleBooking)
	refused(t, s, hold(1, 1, 8, 1, 5), reservation.ErrorDuplicateBooking)
	refused(t, s, hold(2, 9, 8, 1, 5), reservation.ErrorUnknownItem)
	refused(t, s, hold(2, 1, 8, 0, 5), reservation.ErrorBadQuantity)
	refused(t, s, hold(2, 1, 8, 1, 0), reservation.ErrorBadQuantity)
	must(t, s, hold(2, 1, 8, 2, 5))
	must(t, s, restock(1, 4))
	must(t, s, cancel(1))
	must(t, s, hold(3, 1, 7, 7, 5))
	sameItem(t, item(s.State("tokyo"), 1), 9, 9)
	refused(t, s, addItem(1, 1), reservation.ErrorDuplicateItem)
	refused(t, s, restock(1, 0), reservation.ErrorBadQuantity)
}

func TestExpiry(t *testing.T) {
	s := NewService()
	must(t, s, addItem(1, 2))
	must(t, s, hold(1, 1, 7, 2, 2))
	refused(t, s, expire(1), reservation.ErrorNotYetDue)
	must(t, s, tick(2))
	refused(t, s, confirm(1), reservation.ErrorHoldExpired)
	must(t, s, expire(1))
	sameItem(t, item(s.State("tokyo"), 1), 2, 0)
	refused(t, s, tick(0), reservation.ErrorBadQuantity)
}

func TestClosedFrozenAndConcurrency(t *testing.T) {
	s := NewService()
	must(t, s, addItem(1, 9))
	must(t, s, hold(1, 1, 7, 1, 9))
	must(t, s, cancel(1))
	for _, c := range []reservation.Command{hold(1, 1, 7, 1, 9), confirm(1), cancel(1), expire(1), fulfill(1)} {
		if o, _ := s.Handle("tokyo", c); o.OK {
			t.Fatalf("cancelled booking accepts %#v", c)
		}
	}
	refused(t, s, cancel(1), reservation.ErrorNotActive)
	refused(t, s, confirm(42), reservation.ErrorUnknownBooking)
	if o, _ := s.Handle("osaka", hold(1, 1, 7, 1, 9)); o.OK || o.Err != reservation.ErrorUnknownItem {
		t.Fatalf("another warehouse: %#v", o)
	}
	_, ver := s.Store.Load("tokyo")
	if ver != 3 {
		t.Fatalf("version %d", ver)
	}
	var ce *ConcurrencyError
	if _, err := s.Store.Append("tokyo", ver-1, nil); !errors.As(err, &ce) {
		t.Fatalf("stale version accepted: %v", err)
	}
}

func active(b reservation.Booking) bool {
	return b.Status == reservation.StatusHeld || b.Status == reservation.StatusConfirmed
}

func TestRandomWalks(t *testing.T) {
	r := NewRng(Seed)
	accepted := map[string]int{}
	for walk := 0; walk < Walks; walk++ {
		var hist []reservation.Event
		now := new(big.Int)
		for step := 0; step < Steps; step++ {
			d := NextDraw(r)
			res := reservation.Decide(reservation.Replay(hist), d.Command())
			if res.Ok {
				hist = append(hist, res.V...)
				accepted[d.Kind]++
			}
			st := reservation.Replay(hist)
			skus := map[string]bool{}
			for _, i := range st.Items {
				if skus[i.Sku.String()] {
					t.Fatalf("duplicate sku %v", i.Sku)
				}
				skus[i.Sku.String()] = true
				if i.Reserved.Cmp(i.Stock) > 0 {
					t.Fatalf("oversold %#v", i)
				}
				held := new(big.Int)
				for _, b := range st.Bookings {
					if active(b) && b.Sku.Cmp(i.Sku) == 0 {
						held.Add(held, b.Qty)
					}
				}
				if held.Cmp(i.Reserved) != 0 {
					t.Fatalf("reserved %v != active quantities %v", i.Reserved, held)
				}
			}
			ids, pairs := map[string]bool{}, map[string]bool{}
			for _, b := range st.Bookings {
				if ids[b.Id.String()] {
					t.Fatalf("duplicate booking id %v", b.Id)
				}
				ids[b.Id.String()] = true
				if active(b) {
					k := b.Customer.String() + "/" + b.Sku.String()
					if pairs[k] {
						t.Fatalf("double booking %s", k)
					}
					pairs[k] = true
				}
			}
			if st.Now.Cmp(now) < 0 {
				t.Fatalf("time went back")
			}
			now = st.Now
		}
	}
	for _, k := range []string{"addItem", "restock", "hold", "confirm", "cancel", "expire", "fulfill", "tick"} {
		if accepted[k] < 20 {
			t.Errorf("%s accepted %d times", k, accepted[k])
		}
	}
	t.Logf("accepted: %v", accepted)
}
