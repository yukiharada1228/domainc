package app

import "reservationapp/reservation"

// Outcome of handling one command.
type Outcome struct {
	OK      bool
	Err     reservation.Error
	State   reservation.State
	Events  []reservation.Event
	Version int
}

// Service handles commands for warehouses (one stream each).
type Service struct{ Store *EventStore }

func NewService() *Service { return &Service{Store: NewEventStore()} }

// Handle loads the history, replays it, decides and appends the events.
func (s *Service) Handle(warehouse string, c reservation.Command) (Outcome, error) {
	evs, ver := s.Store.Load(warehouse)
	r := reservation.Decide(reservation.Replay(evs), c)
	if !r.Ok {
		return Outcome{Err: r.Err}, nil
	}
	v, err := s.Store.Append(warehouse, ver, r.V)
	if err != nil {
		return Outcome{}, err
	}
	return Outcome{OK: true, State: reservation.Replay(append(evs, r.V...)), Events: r.V, Version: v}, nil
}

// State replays a warehouse's history.
func (s *Service) State(warehouse string) reservation.State {
	evs, _ := s.Store.Load(warehouse)
	return reservation.Replay(evs)
}
