// Package app is the approval workflow application in Go: an in-memory event
// store with optimistic concurrency and an application service. The rules
// (Decide / Replay) are the generated façade (package approval).
package app

import (
	"fmt"
	"sync"

	"approvalapp/approval"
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
	streams map[string][]approval.Event
}

func NewEventStore() *EventStore { return &EventStore{streams: map[string][]approval.Event{}} }

// Load returns a copy of the stream and its version.
func (s *EventStore) Load(stream string) ([]approval.Event, int) {
	s.mu.Lock()
	defer s.mu.Unlock()
	evs := s.streams[stream]
	return append([]approval.Event(nil), evs...), len(evs)
}

// Append adds events if the stream is still at the expected version.
func (s *EventStore) Append(stream string, expected int, evs []approval.Event) (int, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	cur := s.streams[stream]
	if len(cur) != expected {
		return 0, &ConcurrencyError{stream, expected, len(cur)}
	}
	s.streams[stream] = append(append([]approval.Event(nil), cur...), evs...)
	return len(s.streams[stream]), nil
}
