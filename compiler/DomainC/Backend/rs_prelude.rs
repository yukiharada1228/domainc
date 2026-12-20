#![allow(unused, dead_code, non_snake_case, non_camel_case_types, clippy::all)]
use std::cmp::Ordering;

/// Arbitrary-precision integer (sign + little-endian base-2^32 magnitude).
/// Bundled so the generated code depends on `std` only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigInt { neg: bool, mag: Vec<u32> }

fn trim(mut v: Vec<u32>) -> Vec<u32> { while v.last() == Some(&0) { v.pop(); } v }
fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
    if a.len() != b.len() { return a.len().cmp(&b.len()); }
    for i in (0..a.len()).rev() { if a[i] != b[i] { return a[i].cmp(&b[i]); } }
    Ordering::Equal
}
fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut r = Vec::with_capacity(a.len().max(b.len()) + 1);
    let mut c: u64 = 0;
    for i in 0..a.len().max(b.len()) {
        let s = *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64 + c;
        r.push(s as u32); c = s >> 32;
    }
    if c > 0 { r.push(c as u32); }
    trim(r)
}
/// a - b for |a| >= |b|
fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut r = Vec::with_capacity(a.len());
    let mut borrow: i64 = 0;
    for i in 0..a.len() {
        let mut d = a[i] as i64 - *b.get(i).unwrap_or(&0) as i64 - borrow;
        if d < 0 { d += 1i64 << 32; borrow = 1; } else { borrow = 0; }
        r.push(d as u32);
    }
    trim(r)
}
fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    if a.is_empty() || b.is_empty() { return vec![]; }
    let mut r = vec![0u64; a.len() + b.len() + 1];
    for i in 0..a.len() {
        let mut c: u64 = 0;
        for j in 0..b.len() {
            let t = r[i + j] + (a[i] as u64) * (b[j] as u64) + c;
            r[i + j] = t & 0xffff_ffff; c = t >> 32;
        }
        let mut k = i + b.len();
        while c > 0 { let t = r[k] + c; r[k] = t & 0xffff_ffff; c = t >> 32; k += 1; }
    }
    trim(r.into_iter().map(|x| x as u32).collect())
}
impl BigInt {
    pub fn zero() -> Self { BigInt { neg: false, mag: vec![] } }
    fn mk(neg: bool, mag: Vec<u32>) -> Self { let mag = trim(mag); let neg = neg && !mag.is_empty(); BigInt { neg, mag } }
    pub fn from_i64(v: i64) -> Self {
        let u = v.unsigned_abs();
        BigInt::mk(v < 0, vec![u as u32, (u >> 32) as u32])
    }
    pub fn add(&self, o: &BigInt) -> BigInt {
        if self.neg == o.neg { return BigInt::mk(self.neg, add_mag(&self.mag, &o.mag)); }
        match cmp_mag(&self.mag, &o.mag) {
            Ordering::Less => BigInt::mk(o.neg, sub_mag(&o.mag, &self.mag)),
            _ => BigInt::mk(self.neg, sub_mag(&self.mag, &o.mag)),
        }
    }
    pub fn neg(&self) -> BigInt { BigInt::mk(!self.neg, self.mag.clone()) }
    pub fn sub(&self, o: &BigInt) -> BigInt { self.add(&o.neg()) }
    pub fn mul(&self, o: &BigInt) -> BigInt { BigInt::mk(self.neg != o.neg, mul_mag(&self.mag, &o.mag)) }
    pub fn cmp_big(&self, o: &BigInt) -> Ordering {
        match (self.neg, o.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmp_mag(&self.mag, &o.mag),
            (true, true) => cmp_mag(&o.mag, &self.mag),
        }
    }
    pub fn lt(&self, o: &BigInt) -> bool { self.cmp_big(o) == Ordering::Less }
    pub fn le(&self, o: &BigInt) -> bool { self.cmp_big(o) != Ordering::Greater }
    pub fn eq_big(&self, o: &BigInt) -> bool { self.cmp_big(o) == Ordering::Equal }
    /// Canonical decimal (`0` or `-?[1-9][0-9]*`).
    pub fn parse(s: &str) -> Option<BigInt> {
        let (neg, digits) = match s.strip_prefix('-') { Some(d) => (true, d), None => (false, s) };
        if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) { return None; }
        if digits.len() > 1 && digits.starts_with('0') { return None; }
        if neg && digits == "0" { return None; }
        let mut mag: Vec<u32> = vec![];
        for c in digits.bytes() {
            mag = add_mag(&mul_mag(&mag, &[10]), &[(c - b'0') as u32]);
        }
        Some(BigInt::mk(neg, mag))
    }
    pub fn to_decimal(&self) -> String {
        if self.mag.is_empty() { return "0".to_string(); }
        let mut mag = self.mag.clone();
        let mut chunks: Vec<u32> = vec![];
        while !mag.is_empty() {
            let mut rem: u64 = 0;
            for i in (0..mag.len()).rev() {
                let cur = (rem << 32) | mag[i] as u64;
                mag[i] = (cur / 1_000_000_000) as u32; rem = cur % 1_000_000_000;
            }
            chunks.push(rem as u32); mag = trim(mag);
        }
        let mut s = String::new();
        if self.neg { s.push('-'); }
        s.push_str(&chunks.last().unwrap().to_string());
        for c in chunks.iter().rev().skip(1) { s.push_str(&format!("{:09}", c)); }
        s
    }
}
/// Lean Nat subtraction (saturating).
// #164: standard traits for application code (same semantics as the
// inherent methods: from_i64, to_decimal, cmp_big).
impl From<i64> for BigInt { fn from(v: i64) -> Self { BigInt::from_i64(v) } }
impl std::fmt::Display for BigInt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.to_decimal()) }
}
impl PartialOrd for BigInt { fn partial_cmp(&self, o: &BigInt) -> Option<Ordering> { Some(self.cmp_big(o)) } }
impl Ord for BigInt { fn cmp(&self, o: &BigInt) -> Ordering { self.cmp_big(o) } }

pub fn nat_sub(a: &BigInt, b: &BigInt) -> BigInt { if a.lt(b) { BigInt::zero() } else { a.sub(b) } }
fn shl1_mag(v: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(v.len() + 1);
    let mut c = 0u32;
    for &x in v { out.push((x << 1) | c); c = x >> 31; }
    if c != 0 { out.push(c); }
    out
}
/// Binary long division of magnitudes; `b` must be non-empty (non-zero).
fn divmod_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut q = vec![0u32; a.len()];
    let mut r: Vec<u32> = vec![];
    for i in (0..a.len() * 32).rev() {
        r = shl1_mag(&r);
        if (a[i / 32] >> (i % 32)) & 1 == 1 { if r.is_empty() { r.push(1); } else { r[0] |= 1; } }
        if cmp_mag(&r, b) != Ordering::Less { r = sub_mag(&r, b); q[i / 32] |= 1 << (i % 32); }
    }
    (trim(q), trim(r))
}
/// Lean Nat division (x / 0 = 0); arguments are non-negative.
pub fn nat_div(a: &BigInt, b: &BigInt) -> BigInt {
    if b.mag.is_empty() { BigInt::zero() } else { BigInt::mk(false, divmod_mag(&a.mag, &b.mag).0) }
}
/// Lean Nat remainder (x % 0 = x); arguments are non-negative.
pub fn nat_mod(a: &BigInt, b: &BigInt) -> BigInt {
    if b.mag.is_empty() { a.clone() } else { BigInt::mk(false, divmod_mag(&a.mag, &b.mag).1) }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Sum<A, B> { L(A), R(B) }

/// Minimal JSON (boundary codecs and fixtures; not part of the logic).
#[derive(Clone, Debug, PartialEq)]
pub enum Json { Null, Bool(bool), Num(String), Str(String), Arr(Vec<Json>), Obj(Vec<(String, Json)>) }

impl Json {
    pub fn get(&self, k: &str) -> Option<&Json> {
        if let Json::Obj(kv) = self { kv.iter().find(|(x, _)| x == k).map(|(_, v)| v) } else { None }
    }
    pub fn exact(&self, keys: &[&str]) -> bool {
        match self { Json::Obj(kv) => kv.len() == keys.len() && keys.iter().all(|k| kv.iter().any(|(x, _)| x == k)), _ => false }
    }
    pub fn parse(s: &str) -> Result<Json, String> {
        let b = s.as_bytes(); let mut i = 0;
        let v = parse_value(b, &mut i)?; skip_ws(b, &mut i);
        if i != b.len() { return Err("trailing data".into()); }
        Ok(v)
    }
    pub fn dump(&self) -> String {
        match self {
            Json::Null => "null".into(), Json::Bool(b) => b.to_string(), Json::Num(n) => n.clone(),
            Json::Str(s) => quote(s),
            Json::Arr(xs) => format!("[{}]", xs.iter().map(|x| x.dump()).collect::<Vec<_>>().join(",")),
            Json::Obj(kv) => format!("{{{}}}", kv.iter().map(|(k, v)| format!("{}:{}", quote(k), v.dump())).collect::<Vec<_>>().join(",")),
        }
    }
    /// Structural equality ignoring object key order.
    pub fn same(&self, o: &Json) -> bool {
        match (self, o) {
            (Json::Obj(a), Json::Obj(b)) => a.len() == b.len() && a.iter().all(|(k, v)| o.get(k).map_or(false, |w| v.same(w))),
            (Json::Arr(a), Json::Arr(b)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.same(y)),
            _ => self == o,
        }
    }
}
fn quote(s: &str) -> String {
    let mut r = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => r.push_str("\\\""), '\\' => r.push_str("\\\\"), '\n' => r.push_str("\\n"),
            '\t' => r.push_str("\\t"), '\r' => r.push_str("\\r"),
            c if (c as u32) < 0x20 => r.push_str(&format!("\\u{:04x}", c as u32)),
            c => r.push(c),
        }
    }
    r.push('"'); r
}
fn skip_ws(b: &[u8], i: &mut usize) { while *i < b.len() && (b[*i] as char).is_ascii_whitespace() { *i += 1; } }
fn parse_value(b: &[u8], i: &mut usize) -> Result<Json, String> {
    skip_ws(b, i);
    if *i >= b.len() { return Err("eof".into()); }
    match b[*i] {
        b'n' if b[*i..].starts_with(b"null") => { *i += 4; Ok(Json::Null) }
        b't' if b[*i..].starts_with(b"true") => { *i += 4; Ok(Json::Bool(true)) }
        b'f' if b[*i..].starts_with(b"false") => { *i += 5; Ok(Json::Bool(false)) }
        b'"' => Ok(Json::Str(parse_str(b, i)?)),
        b'[' => {
            *i += 1; let mut xs = vec![]; skip_ws(b, i);
            if *i < b.len() && b[*i] == b']' { *i += 1; return Ok(Json::Arr(xs)); }
            loop { xs.push(parse_value(b, i)?); skip_ws(b, i);
                if *i < b.len() && b[*i] == b',' { *i += 1; continue; }
                if *i < b.len() && b[*i] == b']' { *i += 1; return Ok(Json::Arr(xs)); }
                return Err("bad array".into()); }
        }
        b'{' => {
            *i += 1; let mut kv = vec![]; skip_ws(b, i);
            if *i < b.len() && b[*i] == b'}' { *i += 1; return Ok(Json::Obj(kv)); }
            loop { skip_ws(b, i); let k = parse_str(b, i)?; skip_ws(b, i);
                if *i >= b.len() || b[*i] != b':' { return Err("bad object".into()); } *i += 1;
                let v = parse_value(b, i)?; kv.push((k, v)); skip_ws(b, i);
                if *i < b.len() && b[*i] == b',' { *i += 1; continue; }
                if *i < b.len() && b[*i] == b'}' { *i += 1; return Ok(Json::Obj(kv)); }
                return Err("bad object".into()); }
        }
        _ => {
            // strict JSON number: -?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?
            let st = *i;
            if *i < b.len() && b[*i] == b'-' { *i += 1; }
            let digits = |i: &mut usize| { let s0 = *i; while *i < b.len() && b[*i].is_ascii_digit() { *i += 1; } *i - s0 };
            if *i < b.len() && b[*i] == b'0' { *i += 1; } else if digits(i) == 0 { return Err("bad value".into()); }
            if *i < b.len() && b[*i] == b'.' { *i += 1; if digits(i) == 0 { return Err("bad number".into()); } }
            if *i < b.len() && (b[*i] == b'e' || b[*i] == b'E') {
                *i += 1; if *i < b.len() && (b[*i] == b'+' || b[*i] == b'-') { *i += 1; }
                if digits(i) == 0 { return Err("bad number".into()); }
            }
            Ok(Json::Num(String::from_utf8_lossy(&b[st..*i]).into_owned()))
        }
    }
}
fn parse_str(b: &[u8], i: &mut usize) -> Result<String, String> {
    if *i >= b.len() || b[*i] != b'"' { return Err("expected string".into()); }
    *i += 1; let mut s: Vec<u8> = vec![];
    while *i < b.len() {
        match b[*i] {
            b'"' => { *i += 1; return String::from_utf8(s).map_err(|_| "utf8".to_string()); }
            b'\\' => { *i += 1; if *i >= b.len() { break; }
                match b[*i] { b'"' => s.push(b'"'), b'\\' => s.push(b'\\'), b'/' => s.push(b'/'), b'n' => s.push(b'\n'),
                    b't' => s.push(b'\t'), b'r' => s.push(b'\r'), b'b' => s.push(8), b'f' => s.push(12),
                    b'u' => {
                        let hex4 = |at: usize| -> Result<u32, String> {
                            if at + 4 > b.len() || !b[at..at + 4].iter().all(|c| c.is_ascii_hexdigit()) { return Err("bad escape".into()); }
                            Ok(u32::from_str_radix(std::str::from_utf8(&b[at..at + 4]).unwrap(), 16).unwrap())
                        };
                        let mut c = hex4(*i + 1)?; *i += 4;
                        if (0xD800..0xDC00).contains(&c) {
                            if *i + 2 < b.len() && b[*i + 1] == b'\\' && b[*i + 2] == b'u' {
                                let lo = hex4(*i + 3)?;
                                if !(0xDC00..0xE000).contains(&lo) { return Err("bad surrogate".into()); }
                                c = 0x10000 + ((c - 0xD800) << 10) + (lo - 0xDC00); *i += 6;
                            } else { return Err("bad surrogate".into()); }
                        } else if (0xDC00..0xE000).contains(&c) { return Err("bad surrogate".into()); }
                        let ch = char::from_u32(c).ok_or("bad escape")?; let mut buf = [0u8; 4];
                        s.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes()); }
                    _ => return Err("bad escape".into()) }
                *i += 1; }
            c if c < 0x20 => return Err("control character in string".into()),
            c => { s.push(c); *i += 1; }
        }
    }
    Err("unterminated string".into())
}
fn dec_big(j: &Json, key: &str, signed: bool) -> Result<BigInt, String> {
    if !j.exact(&[key]) { return Err(format!("expected {{\"{}\": decimal}}", key)); }
    match j.get(key) { Some(Json::Str(s)) if signed || !s.starts_with('-') => BigInt::parse(s).ok_or_else(|| "bad decimal".to_string()),
        _ => Err(format!("expected {{\"{}\": decimal}}", key)) }
}
fn tagged<'a>(j: &'a Json, field: &str) -> Option<(&'a str, Option<&'a Json>)> {
    match j.get("_tag") { Some(Json::Str(t)) => {
        if j.exact(&["_tag", field]) { Some((t.as_str(), j.get(field))) } else if j.exact(&["_tag"]) { Some((t.as_str(), None)) } else { None } }
        _ => None }
}
