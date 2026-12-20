// #163: façade JSON codecs (e2e harness). Every testgen case of decide /
// evolve / replay, decoded into the named types, run through the façade and
// encoded back, equals the Lean result; malformed JSON is rejected.
#[path = "gen/approval.rs"]
mod approval;
use approval::{BigInt, Json};

fn main() {
    let path = std::env::args().nth(1).expect("fixtures path");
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
            "Approval_evolve" => approval::encode_state(&approval::evolve(&approval::decode_state(&pair(0)).unwrap(), &approval::decode_event(&pair(1)).unwrap())),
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
    for src in [r#"{"_tag":"Inl","value":{"id":{"$nat":"1"},"applicant":{"$nat":"2"},"amount":{"$nat":"3"},"extra":1}}"#,
                r#"{"_tag":"Inl","value":{"id":{"$nat":"-1"},"applicant":{"$nat":"2"},"amount":{"$nat":"3"}}}"#,
                r#"{"_tag":"Unknown","value":{}}"#] {
        assert!(approval::decode_event(&Json::parse(src).unwrap()).is_err(), "accepted {}", src);
    }
    let e = approval::Event::Approved { id: BigInt::from_i64(7), approver: BigInt::from_i64(9) };
    assert_eq!(approval::decode_event(&Json::parse(&approval::encode_event(&e).dump()).unwrap()).unwrap(), e);
    println!("FACADE JSON OK {:?}", count);
}
