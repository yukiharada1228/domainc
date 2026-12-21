// Tests for the Rust reservation app (rustc only, std only): scenarios,
// random walks, fixtures; `./app trace` prints the cross-language trace.
// Run: rustc --edition 2021 -D warnings -o app main.rs && ./app
#[path = "gen/reservation.rs"]
mod reservation;
mod store;
mod walk;

use reservation::{BigInt, Booking, Command, Error, Event, Item, State, Status};
use store::{Outcome, Service};
use walk::{draw, Rng, SEED, STEPS, WALKS};

fn n(x: i64) -> BigInt { BigInt::from_i64(x) }
fn add_item(sku: i64, stock: i64) -> Command { Command::AddItem { sku: n(sku), stock: n(stock) } }
fn restock(sku: i64, qty: i64) -> Command { Command::Restock { sku: n(sku), qty: n(qty) } }
fn hold(id: i64, sku: i64, customer: i64, qty: i64, ttl: i64) -> Command {
    Command::Hold { id: n(id), sku: n(sku), customer: n(customer), qty: n(qty), ttl: n(ttl) }
}
fn confirm(id: i64) -> Command { Command::Confirm { id: n(id) } }
fn cancel(id: i64) -> Command { Command::Cancel { id: n(id) } }
fn expire(id: i64) -> Command { Command::Expire { id: n(id) } }
fn fulfill(id: i64) -> Command { Command::Fulfill { id: n(id) } }
fn tick(k: i64) -> Command { Command::Tick { n: n(k) } }

fn ok(s: &mut Service, c: Command) -> Vec<Event> {
    match s.handle("tokyo", &c).unwrap() {
        Outcome::Ok { state, events, version } => {
            assert_eq!(version, s.store.load("tokyo").1, "version after append");
            assert_eq!(state, s.state("tokyo"), "returned state is the replayed state");
            events
        }
        Outcome::Refused(e) => panic!("{:?} refused: {:?}", c, e),
    }
}
fn refused(s: &mut Service, c: Command, want: Error) {
    match s.handle("tokyo", &c).unwrap() {
        Outcome::Refused(e) if e == want => {}
        Outcome::Refused(e) => panic!("{:?}: got {:?}, want {:?}", c, e, want),
        Outcome::Ok { .. } => panic!("{:?} accepted, want {:?}", c, want),
    }
}
fn item(s: &State, sku: i64) -> Item { s.items.iter().find(|i| i.sku == n(sku)).cloned().expect("item") }
fn booking(s: &State, id: i64) -> Booking { s.bookings.iter().find(|b| b.id == n(id)).cloned().expect("booking") }
fn stock_reserved(i: &Item) -> (BigInt, BigInt) { (i.stock.clone(), i.reserved.clone()) }

fn hold_confirm_fulfill() {
    let mut s = Service::default();
    ok(&mut s, add_item(1, 10));
    let evs = ok(&mut s, hold(100, 1, 7, 4, 3));
    assert_eq!(evs, vec![Event::Held { id: n(100), sku: n(1), customer: n(7), qty: n(4), deadline: n(3) }]);
    assert_eq!(stock_reserved(&item(&s.state("tokyo"), 1)), (n(10), n(4)));
    refused(&mut s, fulfill(100), Error::NotConfirmed);
    ok(&mut s, tick(2));
    ok(&mut s, confirm(100));
    refused(&mut s, confirm(100), Error::NotHeld);
    ok(&mut s, fulfill(100));
    assert_eq!(stock_reserved(&item(&s.state("tokyo"), 1)), (n(6), n(0)));
    assert_eq!(booking(&s.state("tokyo"), 100).status, Status::Fulfilled);
}

fn no_oversell_no_double_booking() {
    let mut s = Service::default();
    ok(&mut s, add_item(1, 5));
    ok(&mut s, hold(1, 1, 7, 3, 5));
    refused(&mut s, hold(2, 1, 8, 3, 5), Error::InsufficientStock);
    refused(&mut s, hold(2, 1, 7, 1, 5), Error::DoubleBooking);
    refused(&mut s, hold(1, 1, 8, 1, 5), Error::DuplicateBooking);
    refused(&mut s, hold(2, 9, 8, 1, 5), Error::UnknownItem);
    refused(&mut s, hold(2, 1, 8, 0, 5), Error::BadQuantity);
    refused(&mut s, hold(2, 1, 8, 1, 0), Error::BadQuantity);
    ok(&mut s, hold(2, 1, 8, 2, 5));
    ok(&mut s, restock(1, 4));
    ok(&mut s, cancel(1));
    ok(&mut s, hold(3, 1, 7, 7, 5));
    assert_eq!(stock_reserved(&item(&s.state("tokyo"), 1)), (n(9), n(9)));
    refused(&mut s, add_item(1, 1), Error::DuplicateItem);
    refused(&mut s, restock(1, 0), Error::BadQuantity);
}

fn expiry() {
    let mut s = Service::default();
    ok(&mut s, add_item(1, 2));
    ok(&mut s, hold(1, 1, 7, 2, 2));
    refused(&mut s, expire(1), Error::NotYetDue);
    ok(&mut s, tick(2));
    refused(&mut s, confirm(1), Error::HoldExpired);
    ok(&mut s, expire(1));
    assert_eq!(stock_reserved(&item(&s.state("tokyo"), 1)), (n(2), n(0)));
    refused(&mut s, tick(0), Error::BadQuantity);
}

fn closed_frozen_and_concurrency() {
    let mut s = Service::default();
    ok(&mut s, add_item(1, 9));
    ok(&mut s, hold(1, 1, 7, 1, 9));
    ok(&mut s, cancel(1));
    for c in [hold(1, 1, 7, 1, 9), confirm(1), cancel(1), expire(1), fulfill(1)] {
        assert!(matches!(s.handle("tokyo", &c).unwrap(), Outcome::Refused(_)), "cancelled booking accepted {:?}", c);
    }
    refused(&mut s, cancel(1), Error::NotActive);
    refused(&mut s, confirm(42), Error::UnknownBooking);
    assert!(matches!(s.handle("osaka", &hold(1, 1, 7, 1, 9)).unwrap(), Outcome::Refused(Error::UnknownItem)));
    let (_, v) = s.store.load("tokyo");
    assert_eq!(v, 3);
    assert!(s.store.append("tokyo", v - 1, &[]).is_err(), "stale version accepted");
}

fn active(b: &Booking) -> bool { b.status == Status::Held || b.status == Status::Confirmed }

fn random_walks() {
    let mut r = Rng(SEED);
    let mut accepted = std::collections::BTreeMap::new();
    for _ in 0..WALKS {
        let mut hist: Vec<Event> = vec![];
        let mut now = n(0);
        for _ in 0..STEPS {
            let d = draw(&mut r);
            if let Ok(evs) = reservation::decide(&reservation::replay(&hist), &d.command()) {
                hist.extend(evs);
                *accepted.entry(d.kind).or_insert(0) += 1;
            }
            let st = reservation::replay(&hist);
            for (k, i) in st.items.iter().enumerate() {
                assert!(st.items[k + 1..].iter().all(|o| o.sku != i.sku), "duplicate sku {:?}", i);
                assert!(i.reserved <= i.stock, "oversold {:?}", i);
                let held = st.bookings.iter().filter(|b| active(b) && b.sku == i.sku).fold(n(0), |a, b| a.add(&b.qty));
                assert_eq!(held, i.reserved, "reserved = active quantities {:?}", i);
            }
            for (k, b) in st.bookings.iter().enumerate() {
                let rest = &st.bookings[k + 1..];
                assert!(rest.iter().all(|o| o.id != b.id), "duplicate booking id {:?}", b);
                assert!(!active(b) || rest.iter().all(|o| !(active(o) && o.customer == b.customer && o.sku == b.sku)), "double booking {:?}", b);
            }
            assert!(st.now >= now, "time went back");
            now = st.now.clone();
        }
    }
    for k in ["addItem", "restock", "hold", "confirm", "cancel", "expire", "fulfill", "tick"] {
        let c = accepted.get(k).copied().unwrap_or(0);
        assert!(c >= 20, "{} accepted {} times", k, c);
    }
    println!("accepted: {:?}", accepted);
}

/// Every testgen case of decide / evolve / replay, decoded into the named
/// types, run through the façade and encoded back, equals the Lean result.
fn fixtures() {
    use reservation::Json;
    let path = std::env::var("RESERVATION_FIXTURES").unwrap_or_else(|_| "../fixtures/reservation.fixtures.json".into());
    let fx = Json::parse(&std::fs::read_to_string(path).expect("fixtures")).expect("json");
    let cases = match fx.get("cases") { Some(Json::Arr(xs)) => xs.clone(), _ => panic!("cases") };
    let tagged = |tag: &str, field: &str, v: Json| Json::Obj(vec![("_tag".into(), Json::Str(tag.into())), (field.into(), v)]);
    let mut count = std::collections::BTreeMap::new();
    for (i, c) in cases.iter().enumerate() {
        let f = match c.get("fn") { Some(Json::Str(f)) => f.clone(), _ => panic!("fn") };
        let arg = c.get("arg").unwrap();
        let pair = |k: usize| match arg { Json::Arr(xs) => xs[k].clone(), _ => panic!("pair") };
        let got = match f.as_str() {
            "Reservation_decide" => {
                let s = reservation::decode_state(&pair(0)).unwrap();
                let cmd = reservation::decode_command(&pair(1)).unwrap();
                match reservation::decide(&s, &cmd) {
                    Ok(evs) => tagged("Ok", "value", Json::Arr(evs.iter().map(reservation::encode_event).collect())),
                    Err(e) => tagged("Error", "error", reservation::encode_error(&e)),
                }
            }
            "Reservation_evolve" => {
                let s = reservation::decode_state(&pair(0)).unwrap();
                let e = reservation::decode_event(&pair(1)).unwrap();
                reservation::encode_state(&reservation::evolve(&s, &e))
            }
            "Reservation_replay" => {
                let h: Vec<Event> = match arg { Json::Arr(xs) => xs.iter().map(|j| reservation::decode_event(j).unwrap()).collect(), _ => panic!("list") };
                reservation::encode_state(&reservation::replay(&h))
            }
            _ => continue,
        };
        *count.entry(f.clone()).or_insert(0) += 1;
        assert!(got.same(c.get("expected").unwrap()), "case {} {}: got {} want {}", i, f, got.dump(), c.get("expected").unwrap().dump());
    }
    for f in ["Reservation_decide", "Reservation_evolve", "Reservation_replay"] { assert!(count.get(f).copied().unwrap_or(0) > 0, "no {} cases", f); }
    // malformed JSON is rejected; a round trip through text works
    for src in [r#"{"_tag":"Inl","value":{"sku":{"$nat":"1"},"stock":{"$nat":"2"},"extra":1}}"#,
                r#"{"_tag":"Inl","value":{"sku":{"$nat":"-1"},"stock":{"$nat":"2"}}}"#,
                r#"{"_tag":"Inr","value":{"_tag":"Inr","value":{"_tag":"Inl","value":{"id":{"$nat":"1"}}}}}"#,
                r#"{"_tag":"Unknown","value":{}}"#] {
        assert!(reservation::decode_event(&Json::parse(src).unwrap()).is_err(), "accepted {}", src);
    }
    let e = Event::Held { id: n(7), sku: n(1), customer: n(9), qty: n(2), deadline: n(5) };
    let back = reservation::decode_event(&Json::parse(&reservation::encode_event(&e).dump()).unwrap()).unwrap();
    assert_eq!(back, e);
    println!("fixtures: {:?}", count);
}

/// Cross-language trace (see app/test/trace.ts).
fn trace() {
    use reservation::Json;
    let mut r = Rng(SEED);
    let num = |x: i64| Json::Num(x.to_string());
    let mut walks = vec![];
    for _ in 0..WALKS {
        let mut hist: Vec<Event> = vec![];
        let mut steps = vec![];
        for _ in 0..STEPS {
            let d = draw(&mut r);
            let outcome = match reservation::decide(&reservation::replay(&hist), &d.command()) {
                Ok(evs) => { hist.extend(evs); "ok".to_string() }
                Err(e) => match reservation::encode_error(&e) { Json::Str(s) => s, j => j.dump() },
            };
            steps.push(Json::Arr(vec![Json::Str(d.kind.into()), num(d.sku), num(d.id), num(d.who), num(d.qty), num(d.ttl), num(d.stock), num(d.n), Json::Str(outcome)]));
        }
        walks.push(Json::Obj(vec![("steps".into(), Json::Arr(steps)), ("state".into(), reservation::encode_state(&reservation::replay(&hist)))]));
    }
    println!("{}", Json::Arr(walks).dump());
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("trace") { trace(); return; }
    let tests: [(&str, fn()); 6] = [("hold, confirm, fulfill", hold_confirm_fulfill), ("no oversell, no double booking", no_oversell_no_double_booking),
        ("expiry", expiry), ("closed frozen, concurrency", closed_frozen_and_concurrency), ("random walks", random_walks), ("fixtures", fixtures)];
    for (name, f) in tests { f(); println!("ok {}", name); }
}
