package app

import "approvalapp/approval"

// Outcome of handling one command.
type Outcome struct {
	OK      bool
	Err     approval.Error
	State   approval.State
	Events  []approval.Event
	Version int
}

// Service handles commands for departments (one stream each).
type Service struct{ Store *EventStore }

func NewService() *Service { return &Service{Store: NewEventStore()} }

// Handle loads the history, replays it, decides and appends the events.
func (s *Service) Handle(dept string, c approval.Command) (Outcome, error) {
	evs, ver := s.Store.Load(dept)
	r := approval.Decide(approval.Replay(evs), c)
	if !r.Ok {
		return Outcome{Err: r.Err}, nil
	}
	v, err := s.Store.Append(dept, ver, r.V)
	if err != nil {
		return Outcome{}, err
	}
	return Outcome{OK: true, State: approval.Replay(append(evs, r.V...)), Events: r.V, Version: v}, nil
}

// State replays a department's history.
func (s *Service) State(dept string) approval.State {
	evs, _ := s.Store.Load(dept)
	return approval.Replay(evs)
}
