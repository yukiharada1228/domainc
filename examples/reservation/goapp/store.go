// Package app is the reservation application in Go: an in-memory event
// store with optimistic concurrency and an application service. The rules
// (Decide / Replay) are the generated façade (package reservation).
package app

import (
	"fmt"
	"sync"

	"reservationapp/reservation"
)

// ConcurrencyError reports a stale expected version.
type ConcurrencyError struct {
	Stream           string
	Expected, Actual int
}

func (e *ConcurrencyError) Error() string {
	return fmt.Sprintf("stream %s: expected version %d, found %d", e.Stream, e.Expected, e.Actual)
}

// EventStore keeps each stream's events in order.
type EventStore struct {
	mu      sync.Mutex
	streams map[string][]reservation.Event
}

func NewEventStore() *EventStore { return &EventStore{streams: map[string][]reservation.Event{}} }

// Load returns a copy of the stream and its version.
func (s *EventStore) Load(stream string) ([]reservation.Event, int) {
	s.mu.Lock()
	defer s.mu.Unlock()
	evs := s.streams[stream]
	return append([]reservation.Event(nil), evs...), len(evs)
}

// Append adds events if the stream is still at the expected version.
func (s *EventStore) Append(stream string, expected int, evs []reservation.Event) (int, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	cur := s.streams[stream]
	if len(cur) != expected {
		return 0, &ConcurrencyError{stream, expected, len(cur)}
	}
	s.streams[stream] = append(append([]reservation.Event(nil), cur...), evs...)
	return len(s.streams[stream]), nil
}
