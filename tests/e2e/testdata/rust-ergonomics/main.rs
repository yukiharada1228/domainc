// #164: slices for list parameters; BigInt From / Display / Ord agree with
// from_i64 / to_decimal / cmp_big (e2e harness).
#[path = "gen/approval.rs"]
mod m;
use m::BigInt;
fn main() {
    let a = m::replay(&[]);
    let b = m::replay(&Vec::new());
    assert_eq!(a, b);
    let xs = [-5i64, -1, 0, 1, 7, i64::MAX, i64::MIN];
    for p in xs {
        for q in xs {
            let (x, y) = (BigInt::from(p), BigInt::from(q));
            assert_eq!(x.cmp(&y), p.cmp(&q));
            assert_eq!(x < y, x.lt(&y));
        }
        assert_eq!(BigInt::from(p).to_string(), p.to_string());
    }
    let big = BigInt::parse("18446744073709551617").unwrap();
    assert!(big > BigInt::from(i64::MAX));
    assert_eq!(format!("{}", big), "18446744073709551617");
    assert!(BigInt::parse("-18446744073709551617").unwrap() < BigInt::from(i64::MIN));
    println!("RUST ERGONOMICS OK");
}
