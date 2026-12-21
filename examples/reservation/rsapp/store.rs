// In-memory event store with optimistic concurrency, and the application
// service. The rules (decide / replay) are the generated façade.
use crate::reservation::{decide, replay, Command, Error, Event, State};
use std::collections::HashMap;

#[derive(Debug, PartialEq)]
pub struct ConcurrencyError { pub stream: String, pub expected: usize, pub actual: usize }

#[derive(Default)]
pub struct EventStore { streams: HashMap<String, Vec<Event>> }

impl EventStore {
    pub fn load(&self, stream: &str) -> (Vec<Event>, usize) {
        let evs = self.streams.get(stream).cloned().unwrap_or_default();
        let v = evs.len();
        (evs, v)
    }
    pub fn append(&mut self, stream: &str, expected: usize, evs: &[Event]) -> Result<usize, ConcurrencyError> {
        let cur = self.streams.entry(stream.to_string()).or_default();
        if cur.len() != expected {
            return Err(ConcurrencyError { stream: stream.to_string(), expected, actual: cur.len() });
        }
        cur.extend_from_slice(evs);
        Ok(cur.len())
    }
}

pub enum Outcome { Ok { state: State, events: Vec<Event>, version: usize }, Refused(Error) }

#[derive(Default)]
pub struct Service { pub store: EventStore }

impl Service {
    pub fn handle(&mut self, warehouse: &str, c: &Command) -> Result<Outcome, ConcurrencyError> {
        let (evs, ver) = self.store.load(warehouse);
        match decide(&replay(&evs), c) {
            Err(e) => Ok(Outcome::Refused(e)),
            Ok(new) => {
                let version = self.store.append(warehouse, ver, &new)?;
                let mut all = evs;
                all.extend(new.iter().cloned());
                Ok(Outcome::Ok { state: replay(&all), events: new, version })
            }
        }
    }
    pub fn state(&self, warehouse: &str) -> State { replay(&self.store.load(warehouse).0) }
}
