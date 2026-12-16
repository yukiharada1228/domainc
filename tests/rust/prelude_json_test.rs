fn main() {
    for bad in ["+", "--", "1e", ".", "01", "-", "1.", "\"\\u+041\"", "\"\\ud83d\"", "\"\u{1}\"", "\"\\ude00\"", "[1,]"] {
        assert!(Json::parse(bad).is_err(), "accepted {:?}", bad);
    }
    for good in ["0", "-1", "1.5e+3", "\"\\ud83d\\ude00\"", "\"a\\tb\"", "{\"k\":[null,true]}"] {
        let j = Json::parse(good).unwrap_or_else(|e| panic!("rejected {:?}: {}", good, e));
        assert!(j.same(&Json::parse(&j.dump()).unwrap()), "roundtrip {:?}", good);
    }
    assert_eq!(Json::parse("\"\\ud83d\\ude00\"").unwrap(), Json::Str("😀".into()));
    assert!(Json::parse(&Json::Str("a\tb\u{1}".into()).dump()).is_ok());
    println!("json ok");
}
