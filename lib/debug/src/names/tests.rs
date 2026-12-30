use super::*;

/// Where the last function of [`table`] ends.
const END: u64 = 0x1_0040;

/// A table by hand: `a::b` at 0x10000 of 16 bytes, `é` right after it of 4, a gap of 12, and
/// another `a::b` at 0x10020 of 32.
fn table() -> Vec<u8> {
    let mut bytes = b"r9n\x01----".to_vec();
    bytes.extend([0, 0, 1, 0, 0, 0, 0, 0]);
    bytes.extend([3, 0, 0, 0, 8, 0, 0, 0]);
    bytes.extend([0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0]);
    bytes.extend([16, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0]);
    bytes.extend([32, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0]);
    bytes.extend(b"a::b\0\xc3\xa9\0");
    summed(bytes)
}

/// The bytes to try in each place: all of them, but some under Miri, which is slow.
fn tried() -> impl Iterator<Item = u8> {
    (0..=u8::MAX).step_by(if cfg!(miri) { 51 } else { 1 })
}

/// `bytes` with the checksum that belongs to them.
fn summed(mut bytes: Vec<u8>) -> Vec<u8> {
    let sum = checksum(&bytes[SUMMED..]);
    bytes[4..8].copy_from_slice(&sum.to_le_bytes());
    bytes
}

/// The table with `new` at `at`, and a checksum that is right.
fn with(at: usize, new: &[u8]) -> Vec<u8> {
    let mut bytes = table();
    bytes[at..at + new.len()].copy_from_slice(new);
    summed(bytes)
}

/// Ask a table for all it has, near each of its functions and at the ends of the numbers, and
/// check that what it says is in itself right.
fn use_all(names: &Names) {
    let mut free = 0;
    for function in names.functions() {
        let last = function.start + u64::from(function.len - 1);
        assert!(function.start >= free && !function.name.is_empty());
        for address in [function.start, last] {
            assert_eq!(names.find(address), Some(function));
        }
        free = last;
    }
    for address in [0, 1, u64::from(u32::MAX), u64::MAX - 1, u64::MAX] {
        names.find(address);
    }
}

#[test]
fn the_checksum_is_the_published_one() {
    assert_eq!(checksum(b""), 0x811c_9dc5);
    assert_eq!(checksum(b"a"), 0xe40c_292c);
    assert_eq!(checksum(b"foobar"), 0xbf9c_f968);
}

#[test]
fn an_address_has_the_name_of_its_function() {
    let table = table();
    let names = Names::parse(&table).unwrap();
    let name = |address| names.find(address).map(|function| function.name);
    for address in 0x1_0000..0x1_0010 {
        assert_eq!(name(address), Some("a::b"));
    }
    for address in 0x1_0010..0x1_0014 {
        assert_eq!(name(address), Some("é"));
    }
    for address in 0x1_0020..END {
        assert_eq!(
            names.find(address),
            Some(Function { name: "a::b", start: 0x1_0020, len: 32 }),
            "{address:#x}"
        );
    }
    for address in (0x1_0014..0x1_0020).chain([0, 0xffff, END, END + 1, u64::MAX]) {
        assert_eq!(name(address), None, "{address:#x}");
    }
    assert_eq!(names.functions().count(), 3);
    use_all(&names);
}

#[test]
fn a_table_can_be_empty_and_at_the_top_of_the_addresses() {
    let mut empty = table();
    empty.truncate(HEADER_LEN);
    empty[16..24].fill(0);
    let empty = summed(empty);
    let names = Names::parse(&empty).unwrap();
    assert_eq!((names.functions().count(), names.find(0x1_0000)), (0, None));

    let top = with(8, &(u64::MAX - 0x40).to_le_bytes());
    let names = Names::parse(&top).unwrap();
    assert_eq!(names.find(u64::MAX - 1).unwrap().name, "a::b");
    assert_eq!(names.find(u64::MAX), None);
    use_all(&names);
}

#[test]
fn a_table_that_is_cut_short_or_goes_on_is_an_error() {
    let mut whole = table();
    for len in 0..whole.len() {
        assert_eq!(Names::parse(&whole[..len]).err(), Some(Error::BadNames), "{len}");
        if len >= SUMMED {
            let cut = summed(whole[..len].to_vec());
            assert_eq!(Names::parse(&cut).err(), Some(Error::BadNames), "{len}, summed");
        }
    }
    whole.push(0);
    assert!(Names::parse(&summed(whole)).is_err());
}

#[test]
fn any_other_byte_is_an_error() {
    let table = table();
    for at in 0..table.len() {
        for byte in tried().filter(|&byte| byte != table[at]) {
            let mut bytes = table.clone();
            bytes[at] = byte;
            assert_eq!(Names::parse(&bytes).err(), Some(Error::BadNames), "{byte:#x} at {at}");
        }
    }
}

#[test]
fn a_rule_that_is_broken_is_an_error() {
    let big = u32::MAX.to_le_bytes();
    let names = HEADER_LEN + 3 * ENTRY_LEN;
    let entry = |index: usize, field: usize| HEADER_LEN + index * ENTRY_LEN + field * 4;
    for (what, bytes) in [
        ("another version", with(3, &[2])),
        ("the last address wraps", with(8, &(u64::MAX - 0x3f).to_le_bytes())),
        ("too many entries", with(16, &[4])),
        ("too few entries", with(16, &[2])),
        ("entries without end", with(16, &big)),
        ("longer names", with(20, &[9])),
        ("names without end", with(20, &big)),
        ("overlap", with(entry(1, 0), &[15])),
        ("out of order", with(entry(2, 0), &[0])),
        ("no length", with(entry(1, 1), &[0])),
        ("into the next", with(entry(1, 1), &[17])),
        ("a length without end", with(entry(0, 1), &big)),
        ("a name past the end", with(entry(1, 2), &[8])),
        ("a name far past the end", with(entry(1, 2), &big)),
        ("a name from its middle", with(entry(1, 2), &[1])),
        ("a name from the middle of a letter", with(entry(1, 2), &[6])),
        ("an empty name", with(names, &[0])),
        ("a new line in a name", with(names + 1, b"\n")),
        ("an escape in a name", with(names + 1, b"\x1b")),
        ("a delete in a name", with(names + 1, b"\x7f")),
        ("a control character of two bytes in a name", with(names + 5, b"\xc2\x9b")),
        ("names that are not text", with(names + 5, &[0xff])),
        ("the last name without its end", with(names + 7, b"x")),
    ] {
        assert_eq!(Names::parse(&bytes).err(), Some(Error::BadNames), "{what}");
    }
}

#[test]
fn a_table_that_is_wrong_and_has_a_right_checksum_does_no_harm() {
    let mut accepted = 0;
    for at in SUMMED..table().len() {
        for byte in tried() {
            if let Ok(names) = Names::parse(&with(at, &[byte])) {
                use_all(&names);
                accepted += 1;
            }
        }
        if at + 4 <= table().len() {
            for word in [0, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX - 1, u32::MAX] {
                if let Ok(names) = Names::parse(&with(at, &word.to_le_bytes())) {
                    use_all(&names);
                }
            }
        }
    }
    assert!(accepted > 0);
}

/// A table with `entries`, each a start, a length and the place of a name, and a right checksum.
fn made(base: u64, entries: &[[u32; 3]], names: &[u8]) -> Vec<u8> {
    let mut bytes = b"r9n\x01----".to_vec();
    bytes.extend(base.to_le_bytes());
    bytes.extend((entries.len() as u32).to_le_bytes());
    bytes.extend((names.len() as u32).to_le_bytes());
    bytes.extend(entries.as_flattened().iter().flat_map(|number| number.to_le_bytes()));
    bytes.extend(names);
    summed(bytes)
}

#[test]
#[cfg_attr(miri, ignore)]
fn a_table_has_a_greatest_length() {
    let mut names = vec![b'x'; LEN_MAX - HEADER_LEN - ENTRY_LEN];
    *names.last_mut().unwrap() = 0;
    assert!(Names::parse(&made(0, &[[0, 1, 0]], &names)).is_ok());
    names.insert(0, b'x');
    assert_eq!(Names::parse(&made(0, &[[0, 1, 0]], &names)).err(), Some(Error::BadNames));
}

#[test]
fn a_table_by_chance_finds_what_a_plain_search_does() {
    let mut state = 0x1234_5678_9abc_def1_u64;
    let mut random = |below: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % below
    };
    let rounds = if cfg!(miri) { 300 } else { 100_000 };
    let mut accepted = 0;
    for _ in 0..rounds {
        let mut entries: Vec<_> = (0..random(5))
            .map(|_| [random(40) as u32, random(12) as u32, random(9) as u32])
            .collect();
        if random(4) != 0 {
            entries.sort();
        }
        let names: Vec<u8> = (0..random(9)).map(|_| b"\0a\xc3\xa9"[random(4) as usize]).collect();
        let base = if random(4) == 0 { u64::MAX - random(60) } else { random(100) };
        let bytes = made(base, &entries, &names);
        let Ok(names) = Names::parse(&bytes) else { continue };
        accepted += 1;
        use_all(&names);
        for address in (0..64).map(|offset| base.wrapping_add(offset)) {
            let is_in = |[start, len, _]: &&[u32; 3]| {
                let offset = address.checked_sub(base);
                offset.is_some_and(|at| (*start as u64..*start as u64 + *len as u64).contains(&at))
            };
            let start = entries.iter().find(is_in).map(|entry| base + u64::from(entry[0]));
            assert_eq!(names.find(address).map(|function| function.start), start);
        }
    }
    assert!(accepted > rounds / 100, "{accepted}");
}
