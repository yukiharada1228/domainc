// Tests for the Rust approval app (rustc only, std only): scenarios, random
// walks. Run: rustc --edition 2021 -D warnings -o app main.rs && ./app
#[path = "gen/approval.rs"]
mod approval;
mod store;

use approval::{BigInt, Command, Error, Status};
use store::{Outcome, Service};

fn n(x: i64) -> BigInt { BigInt::from_i64(x) }
fn submit(id: i64, applicant: i64, amount: i64) -> Command { Command::Submit { id: n(id), applicant: n(applicant), amount: n(amount) } }
fn approve(id: i64, approver: i64) -> Command { Command::Approve { id: n(id), approver: n(approver) } }
fn send_back(id: i64) -> Command { Command::SendBack { id: n(id) } }
fn resubmit(id: i64, amount: i64) -> Command { Command::Resubmit { id: n(id), amount: n(amount) } }
fn withdraw(id: i64) -> Command { Command::Withdraw { id: n(id) } }
fn finalize(id: i64) -> Command { Command::Finalize { id: n(id) } }

fn ok(s: &mut Service, c: Command) -> Vec<approval::Event> {
    match s.handle("sales", &c).unwrap() {
        Outcome::Ok { state, events, version } => {
            assert_eq!(version, s.store.load("sales").1, "version after append");
            assert_eq!(state, s.state("sales"), "returned state is the replayed state");
            events
        }
        Outcome::Refused(e) => panic!("{:?} refused: {:?}", c, e),
    }
}
fn refused(s: &mut Service, c: Command, want: Error) {
    match s.handle("sales", &c).unwrap() {
        Outcome::Refused(e) if e == want => {}
        Outcome::Refused(e) => panic!("{:?}: got {:?}, want {:?}", c, e, want),
        Outcome::Ok { .. } => panic!("{:?} accepted, want {:?}", c, want),
    }
}
fn find(s: &approval::State, id: i64) -> approval::Request {
    s.requests.iter().find(|r| r.id == n(id)).cloned().expect("request")
}

fn small_expense() {
    let mut s = Service::default();
    ok(&mut s, submit(1, 10, 99999));
    refused(&mut s, finalize(1), Error::InsufficientApprovals);
    let evs = ok(&mut s, approve(1, 20));
    assert_eq!(evs, vec![approval::Event::Approved { id: n(1), approver: n(20) }]);
    ok(&mut s, finalize(1));
    assert_eq!(find(&s.state("sales"), 1).status, Status::Finalized);
}

fn large_expense() {
    let mut s = Service::default();
    ok(&mut s, submit(1, 10, 100000));
    refused(&mut s, approve(1, 10), Error::SelfApproval);
    ok(&mut s, approve(1, 20));
    refused(&mut s, approve(1, 20), Error::AlreadyApproved);
    refused(&mut s, finalize(1), Error::InsufficientApprovals);
    ok(&mut s, approve(1, 30));
    ok(&mut s, finalize(1));
}

fn send_back_voids() {
    let mut s = Service::default();
    ok(&mut s, submit(1, 10, 150000));
    ok(&mut s, approve(1, 20));
    ok(&mut s, approve(1, 30));
    ok(&mut s, send_back(1));
    let r = find(&s.state("sales"), 1);
    assert!(r.approvals.is_empty() && r.status == Status::Returned);
    refused(&mut s, approve(1, 40), Error::NotPending);
    refused(&mut s, finalize(1), Error::NotPending);
    refused(&mut s, resubmit(1, 0), Error::BadAmount);
    ok(&mut s, resubmit(1, 50000));
    refused(&mut s, resubmit(1, 50000), Error::NotReturned);
    ok(&mut s, approve(1, 20));
    ok(&mut s, finalize(1));
}

fn closed_requests() {
    let mut s = Service::default();
    ok(&mut s, submit(1, 10, 10));
    ok(&mut s, approve(1, 20));
    ok(&mut s, finalize(1));
    for c in [submit(1, 11, 5), approve(1, 30), send_back(1), resubmit(1, 5), withdraw(1), finalize(1)] {
        assert!(matches!(s.handle("sales", &c).unwrap(), Outcome::Refused(_)), "finalized request accepted {:?}", c);
    }
    ok(&mut s, submit(2, 10, 10));
    ok(&mut s, withdraw(2));
    refused(&mut s, withdraw(2), Error::Closed);
    refused(&mut s, approve(9, 20), Error::UnknownRequest);
    refused(&mut s, submit(3, 10, 0), Error::BadAmount);
}

fn concurrency() {
    let mut s = Service::default();
    ok(&mut s, submit(1, 10, 10));
    let (_, v) = s.store.load("sales");
    assert!(s.store.append("sales", v - 1, &[]).is_err(), "stale version accepted");
}

/// mulberry32, the same generator and seed as the TS and Go apps.
pub struct Rng(u32);
impl Rng {
    pub fn next(&mut self, k: u32) -> u32 {
        self.0 = self.0.wrapping_add(0x6d2b79f5);
        let mut t = self.0;
        t = (t ^ (t >> 15)).wrapping_mul(1 | t);
        t = (t.wrapping_add((t ^ (t >> 7)).wrapping_mul(61 | t))) ^ t;
        (t ^ (t >> 14)) % k
    }
}
const AMOUNTS: [i64; 5] = [0, 1, 99999, 100000, 250000];
pub fn next_command(r: &mut Rng) -> Command {
    let (id, who) = (r.next(4) as i64, r.next(4) as i64);
    let amount = AMOUNTS[r.next(5) as usize];
    let cs = [submit(id, who, amount), approve(id, who), approve(id, who), send_back(id), resubmit(id, amount), withdraw(id), finalize(id), finalize(id)];
    let k = r.next(cs.len() as u32) as usize;
    cs[k].clone()
}
fn kind(c: &Command) -> &'static str {
    match c {
        Command::Submit { .. } => "submit", Command::Approve { .. } => "approve", Command::SendBack { .. } => "sendBack",
        Command::Resubmit { .. } => "resubmit", Command::Withdraw { .. } => "withdraw", Command::Finalize { .. } => "finalize",
    }
}

fn random_walks() {
    let mut r = Rng(20261220);
    let mut accepted = std::collections::BTreeMap::new();
    let limit = n(100000);
    for _ in 0..200 {
        let mut hist: Vec<approval::Event> = vec![];
        for _ in 0..40 {
            let c = next_command(&mut r);
            if let Ok(evs) = approval::decide(&approval::replay(&hist), &c) {
                hist.extend(evs);
                *accepted.entry(kind(&c)).or_insert(0) += 1;
            }
            let st = approval::replay(&hist);
            for (i, q) in st.requests.iter().enumerate() {
                assert!(st.requests[i + 1..].iter().all(|o| o.id != q.id), "duplicate id {:?}", q);
                for (j, a) in q.approvals.iter().enumerate() {
                    assert!(!q.approvals[j + 1..].contains(a), "double approval {:?}", q);
                    assert!(*a != q.applicant, "self approval {:?}", q);
                }
                let need = if q.amount.lt(&limit) { 1 } else { 2 };
                assert!(q.status != Status::Finalized || q.approvals.len() >= need, "quorum {:?}", q);
                assert!(q.status != Status::Returned || q.approvals.is_empty(), "returned holds approvals {:?}", q);
            }
        }
    }
    for k in ["submit", "approve", "sendBack", "resubmit", "withdraw", "finalize"] {
        let c = accepted.get(k).copied().unwrap_or(0);
        assert!(c >= 20, "{} accepted {} times", k, c);
    }
    println!("accepted: {:?}", accepted);
}

/// Every testgen case of decide / evolve / replay, decoded into the named
/// types, run through the façade and encoded back, equals the Lean result.
fn fixtures() {
    use approval::Json;
    let path = std::env::var("APPROVAL_FIXTURES").unwrap_or_else(|_| "../fixtures/approval.fixtures.json".into());
    let fx = Json::parse(&std::fs::read_to_string(path).expect("fixtures")).expect("json");
    let cases = match fx.get("cases") { Some(Json::Arr(xs)) => xs.clone(), _ => panic!("cases") };
    let tagged = |tag: &str, field: &str, v: Json| Json::Obj(vec![("_tag".into(), Json::Str(tag.into())), (field.into(), v)]);
    let mut count = std::collections::BTreeMap::new();
    for (i, c) in cases.iter().enumerate() {
        let f = match c.get("fn") { Some(Json::Str(f)) => f.clone(), _ => panic!("fn") };
        let arg = c.get("arg").unwrap();
        let pair = |k: usize| match arg { Json::Arr(xs) => xs[k].clone(), _ => panic!("pair") };
        let got = match f.as_str() {
            "Approval_decide" => {
                let s = approval::decode_state(&pair(0)).unwrap();
                let cmd = approval::decode_command(&pair(1)).unwrap();
                match approval::decide(&s, &cmd) {
                    Ok(evs) => tagged("Ok", "value", Json::Arr(evs.iter().map(approval::encode_event).collect())),
                    Err(e) => tagged("Error", "error", approval::encode_error(&e)),
                }
            }
            "Approval_evolve" => {
                let s = approval::decode_state(&pair(0)).unwrap();
                let e = approval::decode_event(&pair(1)).unwrap();
                approval::encode_state(&approval::evolve(&s, &e))
            }
            "Approval_replay" => {
                let h: Vec<approval::Event> = match arg { Json::Arr(xs) => xs.iter().map(|j| approval::decode_event(j).unwrap()).collect(), _ => panic!("list") };
                approval::encode_state(&approval::replay(&h))
            }
            _ => continue,
        };
        *count.entry(f.clone()).or_insert(0) += 1;
        assert!(got.same(c.get("expected").unwrap()), "case {} {}: got {} want {}", i, f, got.dump(), c.get("expected").unwrap().dump());
    }
    for f in ["Approval_decide", "Approval_evolve", "Approval_replay"] { assert!(count.get(f).copied().unwrap_or(0) > 0, "no {} cases", f); }
    // malformed JSON is rejected; a round trip through text works
    for src in [r#"{"_tag":"Inl","value":{"id":{"$nat":"1"},"applicant":{"$nat":"2"},"amount":{"$nat":"3"},"extra":1}}"#,
                r#"{"_tag":"Inl","value":{"id":{"$nat":"-1"},"applicant":{"$nat":"2"},"amount":{"$nat":"3"}}}"#,
                r#"{"_tag":"Unknown","value":{}}"#] {
        assert!(approval::decode_event(&Json::parse(src).unwrap()).is_err(), "accepted {}", src);
    }
    let e = approval::Event::Approved { id: n(7), approver: n(9) };
    let back = approval::decode_event(&Json::parse(&approval::encode_event(&e).dump()).unwrap()).unwrap();
    assert_eq!(back, e);
    println!("fixtures: {:?}", count);
}

/// Cross-language trace (see app/test/trace.ts).
fn trace() {
    use approval::Json;
    let mut r = Rng(20261220);
    let kinds = ["submit", "approve", "approve", "sendBack", "resubmit", "withdraw", "finalize", "finalize"];
    let num = |x: i64| Json::Num(x.to_string());
    let mut walks = vec![];
    for _ in 0..200 {
        let mut hist: Vec<approval::Event> = vec![];
        let mut steps = vec![];
        for _ in 0..40 {
            let (id, who) = (r.next(4) as i64, r.next(4) as i64);
            let amount = AMOUNTS[r.next(5) as usize];
            let k = r.next(kinds.len() as u32) as usize;
            let c = match kinds[k] {
                "submit" => submit(id, who, amount), "approve" => approve(id, who), "sendBack" => send_back(id),
                "resubmit" => resubmit(id, amount), "withdraw" => withdraw(id), _ => finalize(id),
            };
            let outcome = match approval::decide(&approval::replay(&hist), &c) {
                Ok(evs) => { hist.extend(evs); "ok".to_string() }
                Err(e) => match approval::encode_error(&e) { Json::Str(s) => s, j => j.dump() },
            };
            steps.push(Json::Arr(vec![Json::Str(kinds[k].into()), num(id), num(who), num(amount), Json::Str(outcome)]));
        }
        walks.push(Json::Obj(vec![("steps".into(), Json::Arr(steps)), ("state".into(), approval::encode_state(&approval::replay(&hist)))]));
    }
    println!("{}", Json::Arr(walks).dump());
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("trace") { trace(); return; }
    let tests: [(&str, fn()); 7] = [("small expense", small_expense), ("large expense", large_expense), ("send back", send_back_voids),
        ("closed", closed_requests), ("concurrency", concurrency), ("random walks", random_walks), ("fixtures", fixtures)];
    for (name, f) in tests { f(); println!("ok {}", name); }
}
