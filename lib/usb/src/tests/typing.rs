use std::string::String;
use std::vec::Vec;

use crate::{Layout, ReportMap, Typist};

/// The messages for a report of the boot protocol with `modifiers` and `keys`, a blank for each
/// zero byte.
fn report(typist: &mut Typist, modifiers: u8, keys: &[u8]) -> String {
    report_of(typist, 0, modifiers, keys)
}

fn report_of(typist: &mut Typist, source: usize, modifiers: u8, keys: &[u8]) -> String {
    let mut bytes = [0; 8];
    bytes[0] = modifiers;
    bytes[2..2 + keys.len()].copy_from_slice(keys);
    let mut told = Vec::new();
    typist
        .report(source, &ReportMap::boot_keyboard(), &bytes, &mut |message| told.extend(message))
        .unwrap();
    text(told)
}

fn text(told: Vec<u8>) -> String {
    String::from_utf8(told).unwrap().replace('\0', " ")
}

fn repeat(typist: &Typist) -> String {
    let mut told = Vec::new();
    typist.repeat(&mut |message| told.extend(message));
    text(told)
}

#[test]
fn a_letter_goes_down_is_typed_and_goes_up() {
    let mut typist = Typist::new(Layout::Uk);
    assert_eq!(report(&mut typist, 0, &[0x04]), "ka ca ");
    assert_eq!(report(&mut typist, 0, &[0x04]), "");
    assert_eq!(report(&mut typist, 0, &[0x04, 0x05]), "kab cb ");
    assert_eq!(report(&mut typist, 0, &[0x05]), "Kb ");
    assert_eq!(report(&mut typist, 0, &[]), "K ");
}

/// What a game needs: its keys are told of alone and together.
#[test]
fn modifiers_and_arrows_are_told_of_and_type_nothing() {
    let mut typist = Typist::new(Layout::Uk);
    assert_eq!(report(&mut typist, 0x01, &[]), "k\u{f017} ");
    assert_eq!(report(&mut typist, 0x03, &[]), "k\u{f017}\u{f016} ");
    assert_eq!(report(&mut typist, 0x03, &[0x52]), "k\u{f00e}\u{f017}\u{f016} ");
    assert!(typist.held().is_none());
    assert_eq!(report(&mut typist, 0, &[]), "K\u{f017}\u{f016} K\u{f016} K ");
}

#[test]
fn a_key_has_one_name_whatever_is_held_with_it() {
    let mut typist = Typist::new(Layout::Uk);
    assert_eq!(report(&mut typist, 0x02, &[0x04]), "k\u{f016} ka\u{f016} cA ");
    assert_eq!(report(&mut typist, 0, &[0x04]), "Ka ");
    assert_eq!(report(&mut typist, 0, &[]), "K ");
    // ^C, and the pound sign over the 3.
    assert_eq!(report(&mut typist, 0x01, &[0x06]), "k\u{f017} kc\u{f017} c\u{3} ");
    report(&mut typist, 0, &[]);
    assert_eq!(report(&mut typist, 0x20, &[0x20]), "k\u{f016} k3\u{f016} c£ ");
}

#[test]
fn both_shifts_are_one_key_until_both_are_up() {
    let mut typist = Typist::new(Layout::Uk);
    assert_eq!(report(&mut typist, 0x22, &[]), "k\u{f016} k\u{f016} ");
    assert_eq!(report(&mut typist, 0x20, &[]), "K\u{f016} ");
    assert_eq!(report(&mut typist, 0, &[]), "K ");
}

#[test]
fn the_last_key_that_typed_repeats_until_it_is_up() {
    let mut typist = Typist::new(Layout::Uk);
    assert_eq!(repeat(&typist), "");
    report(&mut typist, 0, &[0x04]);
    report(&mut typist, 0, &[0x04, 0x05]);
    assert_eq!(repeat(&typist), "cb ");
    report(&mut typist, 0x02, &[0x04, 0x05]);
    assert_eq!(repeat(&typist), "cB ");
    // Another key that goes up doesn't end it.
    report(&mut typist, 0, &[0x05]);
    assert!(typist.held().is_some());
    report(&mut typist, 0, &[]);
    assert!(typist.held().is_none());
    assert_eq!(repeat(&typist), "");
}

/// F13 and Menu have no name, and Ctrl with @ would be a zero character.
#[test]
fn some_keys_say_nothing() {
    let mut typist = Typist::new(Layout::Us);
    assert_eq!(report(&mut typist, 0, &[0x68, 0x65]), "");
    assert_eq!(report(&mut typist, 0, &[]), "");
    assert_eq!(
        report(&mut typist, 0x03, &[0x1f]),
        "k\u{f017} k\u{f017}\u{f016} k2\u{f017}\u{f016} "
    );
}

#[test]
fn a_bad_report_lets_all_keys_go() {
    let mut typist = Typist::new(Layout::Uk);
    report(&mut typist, 0x01, &[0x04]);
    let mut told = Vec::new();
    let map = ReportMap::boot_keyboard();
    assert!(typist.report(0, &map, &[0; 3], &mut |message| told.extend(message)).is_err());
    assert_eq!(text(told), "K\u{f017} K ");
    assert!(typist.held().is_none());
}

/// The names that `port/src/devinput.rs` lists, by usage.
#[test]
fn every_key_has_its_name() {
    let functions = (0x3a..=0x45).zip(0xf001..);
    let others = [
        (0x4a, 0xf00d),
        (0x52, 0xf00e),
        (0x4b, 0xf00f),
        (0x46, 0xf010),
        (0x50, 0xf011),
        (0x4f, 0xf012),
        (0x4e, 0xf013),
        (0x49, 0xf014),
        (0x4d, 0xf018),
        (0x47, 0xf019),
        (0x51, 0xf800),
        (0x48, 0xf861),
        (0x39, 0xf864),
        (0x53, 0xf865),
    ];
    for (usage, name) in functions.chain(others) {
        let mut typist = Typist::new(Layout::Uk);
        let name = char::from_u32(name).unwrap();
        assert_eq!(report(&mut typist, 0, &[usage]), std::format!("k{name} "), "{usage:#x}");
    }
    for (bit, name) in
        [0xf017, 0xf016, 0xf015, 0xf868, 0xf017, 0xf016, 0xf867, 0xf868].into_iter().enumerate()
    {
        let mut typist = Typist::new(Layout::Uk);
        let name = char::from_u32(name).unwrap();
        assert_eq!(report(&mut typist, 1 << bit, &[]), std::format!("k{name} "));
    }
}

/// All keys at once make no message that is too long.
#[test]
fn any_number_of_keys_fits() {
    let mut typist = Typist::new(Layout::Uk);
    for usage in 4..=0xe7 {
        let event = crate::KeyEvent { usage, is_down: true };
        typist.change(event, &mut |message| {
            assert!(message.len() <= crate::KEYS_MAX + 2);
            assert_eq!(message.iter().filter(|byte| **byte == 0).count(), 1);
            assert!(core::str::from_utf8(message).is_ok());
        });
    }
}

/// Ctrl on one interface makes ^C of a key on another, and each speaks for its own keys only.
#[test]
fn the_interfaces_of_a_keyboard_are_one() {
    let mut typist = Typist::new(Layout::Uk);
    assert_eq!(report_of(&mut typist, 0, 0x01, &[]), "k\u{f017} ");
    assert_eq!(report_of(&mut typist, 1, 0, &[0x06]), "kc\u{f017} c\u{3} ");
    assert_eq!(report_of(&mut typist, 3, 0, &[0x06]), "");
    assert_eq!(report_of(&mut typist, 1, 0, &[]), "");
    assert_eq!(report_of(&mut typist, 0, 0, &[]), "Kc ");
    let mut told = Vec::new();
    typist.release(0, &mut |message| told.extend(message));
    assert!(told.is_empty() && typist.held().is_none());
    typist.release(3, &mut |message| told.extend(message));
    assert_eq!(text(told), "K ");
}
