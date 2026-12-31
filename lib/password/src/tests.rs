use super::*;
use argon2::{AssociatedData, ParamsBuilder};

/// Cheap, for tests that aren't about the cost.
const CHEAP: Cost = Cost { kilobytes: 8, passes: 1, lanes: 1 };

const SALT: [u8; SALT_LEN] = [7; SALT_LEN];

/// The vector of RFC 9106, section 5.3, for Argon2id.
#[test]
fn the_hash_is_that_of_the_rfc() {
    let data = AssociatedData::new(&[4; 12]).unwrap();
    let params = ParamsBuilder::new().m_cost(32).t_cost(3).p_cost(4).data(data).build().unwrap();
    let argon = Argon2::new_with_secret(&[3; 8], Algorithm::Argon2id, Version::V0x13, params);
    let mut blocks = [Block::default(); 32];
    let mut hash = [0; 32];
    argon
        .unwrap()
        .hash_password_into_with_memory(&[1; 32], &[2; 16], &mut hash, &mut blocks[..])
        .unwrap();
    let want = "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659";
    assert_eq!(Some(hash), parse_hex(want));
}

#[test]
fn a_password_lets_in_whom_it_was_set_for() {
    let keys = set("", "ann", b"correct horse", SALT, CHEAP).unwrap();
    let keys = set(&keys, "bob", b"battery staple", [8; SALT_LEN], CHEAP).unwrap();
    for (name, password, is_right) in [
        ("ann", "correct horse", true),
        ("bob", "battery staple", true),
        ("ann", "battery staple", false),
        ("ann", "correct hors", false),
        ("ann", "correct horse ", false),
        ("ann", "", false),
        ("an", "correct horse", false),
        ("", "correct horse", false),
        ("cat", "correct horse", false),
    ] {
        assert_eq!(check(&keys, name, password.as_bytes()), Ok(is_right), "{name} {password}");
    }
    let keys = set(&keys, "ann", b"another one", SALT, CHEAP).unwrap();
    assert_eq!(keys.lines().count(), 2);
    assert_eq!(check(&keys, "ann", b"correct horse"), Ok(false));
    assert_eq!(check(&keys, "ann", b"another one"), Ok(true));
    let keys = remove(&keys, "ann");
    assert_eq!(check(&keys, "ann", b"another one"), Ok(false));
    assert_eq!(check(&keys, "bob", b"battery staple"), Ok(true));
}

/// A line that isn't whole, or asks for too much, lets nobody in, and so do two of one name.
#[test]
fn a_damaged_line_lets_nobody_in() {
    let keys = set("", "ann", b"correct horse", SALT, CHEAP).unwrap();
    let line = keys.trim_end();
    assert_eq!(check(line, "ann", b"correct horse"), Ok(true));
    for len in 0..line.len() {
        assert_eq!(check(&line[..len], "ann", b"correct horse"), Ok(false), "{len}");
    }
    let with = |from: &str, to: &str| line.replacen(from, to, 1);
    for bad in [
        with(":argon2id:", ":argon2i:"),
        with(":argon2id:", "::"),
        with(":8:1:1:", ":7:1:1:"),
        with(":8:1:1:", ":8:0:1:"),
        with(":8:1:1:", ":8:1:0:"),
        with(":8:1:1:", ":+8:1:1:"),
        with(":8:1:1:", ":8:17:1:"),
        with(":8:1:1:", ":8:1:5:"),
        with(":8:1:1:", ":15:1:2:"),
        with(":8:1:1:", ":65537:1:1:"),
        with(":8:1:1:", ":4294967295:4294967295:1:"),
        with(":0707", ":07g7"),
        with(":0707", ":é07"),
    ]
    .iter()
    .chain([&(String::from(line) + ":"), &(String::from(line) + "0"), &(keys.clone() + &keys)])
    {
        assert_ne!(bad, line);
        assert_eq!(check(bad, "ann", b"correct horse"), Ok(false), "{bad}");
    }
}

#[test]
fn a_bad_password_or_name_is_refused() {
    for (name, password, error) in [
        ("", &b"long enough"[..], ERR_NAME),
        ("a:b", b"long enough", ERR_NAME),
        ("a\nb", b"long enough", ERR_NAME),
        ("ann", b"", ERR_SHORT),
        ("ann", b"seven b", ERR_SHORT),
        ("ann", &[b'x'; LEN_MAX + 1], ERR_LONG),
        ("ann", b"long\x03enough", ERR_CONTROL),
    ] {
        assert_eq!(set("", name, password, SALT, CHEAP), Err(error));
    }
    assert!(set("", "ann", &[b'x'; LEN_MAX], SALT, CHEAP).is_ok());
    for cost in [
        Cost { kilobytes: 7, ..CHEAP },
        Cost { kilobytes: 64 * 1024 + 1, ..CHEAP },
        Cost { passes: 0, ..CHEAP },
        Cost { passes: 17, ..CHEAP },
        Cost { lanes: 0, ..CHEAP },
        Cost { lanes: 5, kilobytes: 64, ..CHEAP },
    ] {
        assert_eq!(set("", "ann", b"long enough", SALT, cost), Err(ERR_COST), "{cost:?}");
    }
}

/// The usual cost can be read back, and each thing that goes into a salt changes it.
#[test]
fn a_salt_and_a_cost_are_kept() {
    let keys = set("", "ann", b"correct horse", SALT, COST).unwrap();
    assert!(keys.starts_with("ann:argon2id:19456:2:1:0707"));
    assert_eq!(check(&keys, "ann", b"correct horse"), Ok(true));
    let salts = [&[&b"ab"[..], b"c"][..], &[b"a", b"bc"], &[b"abc"], &[b"abd"], &[]];
    let salts: Vec<_> = salts.iter().map(|parts| salt(parts).unwrap()).collect();
    for (at, salt) in salts.iter().enumerate() {
        assert!(!salts[..at].contains(salt));
    }
}

/// Type `keys` and return what is there then, and what the last key did.
fn typed(keys: &[u8]) -> (Vec<u8>, Pressed) {
    let mut typed = Typed::default();
    let last = keys.iter().fold(Pressed::More, |_, key| typed.push(*key));
    (typed.bytes().into(), last)
}

#[test]
fn keys_correct_what_is_typed() {
    for (keys, bytes, last) in [
        (&b"abc\r"[..], &b"abc"[..], Pressed::Enter),
        (b"abc\n", b"abc", Pressed::Enter),
        (b"\n", b"", Pressed::Enter),
        (b"abx\x7fc", b"abc", Pressed::More),
        (b"abx\x08c", b"abc", Pressed::More),
        (b"\x7f\x7fa", b"a", Pressed::More),
        ("aé\x7f".as_bytes(), b"a", Pressed::More),
        ("a€\x7fb".as_bytes(), b"ab", Pressed::More),
        (b"abc\x15d", b"d", Pressed::More),
        (b"ab\x03", b"ab", Pressed::Stop),
        (b"\x04", b"", Pressed::Stop),
        (b"a\x04", b"a\x04", Pressed::More),
    ] {
        assert_eq!(typed(keys), (bytes.into(), last), "{keys:?}");
    }
}

/// A password that is too long isn't cut to one that would do.
#[test]
fn a_long_password_stays_too_long() {
    for (len, is_right) in [(LEN_MAX, true), (LEN_MAX + 1, false), (LEN_MAX + 50, false)] {
        let (bytes, _) = typed(&alloc::vec![b'x'; len]);
        assert_eq!(set("", "ann", &bytes, SALT, CHEAP).is_ok(), is_right, "{len}");
    }
}
