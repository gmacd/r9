//! Report descriptors and the reports that go with them.

use std::format;
use std::string::String;
use std::vec::Vec;

use super::bytes;
use super::samples::*;
use crate::*;

fn map(hex: &str) -> ReportMap {
    ReportMap::parse(&bytes(hex)).unwrap()
}

fn error(hex: &str) -> Option<Error> {
    ReportMap::parse(&bytes(hex)).err()
}

fn pointer(map: &ReportMap, report: &str) -> Option<Pointer> {
    map.pointer(&bytes(report)).unwrap()
}

/// The usages that are down in one report.
fn keys(map: &ReportMap, report: &str) -> Vec<u8> {
    map.keys(&bytes(report)).unwrap().unwrap().keys.iter().collect()
}

const fn moved(buttons: u32, x: i32, y: i32, wheel: i32) -> Option<Pointer> {
    let (x, y) = (Axis::Relative(x), Axis::Relative(y));
    Some(Pointer { buttons: Some(buttons), x, y, wheel })
}

#[test]
fn keyboards_of_the_specification() {
    for (descriptor, highest) in [(E6_KEYBOARD, 0x65), (B1_KEYBOARD, 0xa4), (QEMU_KEYBOARD, 0xa4)] {
        let map = map(descriptor);
        assert!(map.has_keys() && !map.has_pointer());
        assert_eq!(map.report_len(), 8);
        assert_eq!(keys(&map, "00 00 00 00 00 00 00 00"), []);
        assert_eq!(keys(&map, "00 ff 04 3a 5d 00 00 00"), [0x04, 0x3a, 0x5d], "F.5");
        assert_eq!(keys(&map, "14 00 4c 00 00 00 00 00"), [0x4c, 0xe2, 0xe4], "8.3");
        assert_eq!(keys(&map, "00 00 09 08 07 06 05 04"), [4, 5, 6, 7, 8, 9]);
        let last = format!("00 00 00 00 00 00 00 {highest:x}");
        assert_eq!(keys(&map, &last), [highest]);
        assert_eq!(map.keys(&bytes("00 00 00 00 00 00 00")), Err(Error::Truncated));
        assert_eq!(map.pointer(&bytes("00 00 04 00 00 00 00 00")), Ok(None));
    }
    assert_eq!(keys(&map(E6_KEYBOARD), "00 00 66 00 00 00 00 00"), [], "past its maximum");
}

#[test]
fn boot_keyboard_is_that_of_the_specification() {
    assert_eq!(ReportMap::boot_keyboard(), map(B1_KEYBOARD));
    assert_eq!(ReportMap::boot_keyboard(), map(QEMU_KEYBOARD));
}

#[test]
fn boot_mouse_is_that_of_the_specification() {
    let map = map(E10_MOUSE);
    assert_eq!(ReportMap::boot_mouse(), map);
    assert!(map.has_pointer() && !map.has_keys());
    assert_eq!(map.report_len(), 3);
    assert_eq!(pointer(&map, "00 00 00"), moved(0, 0, 0, 0));
    assert_eq!(pointer(&map, "05 7f 81"), moved(5, 127, -127, 0));
    assert_eq!(pointer(&map, "fa ff 01 55"), moved(2, -1, 1, 0), "the rest is the device's own");
    assert_eq!(map.pointer(&[0, 0]), Err(Error::Truncated));
    assert_eq!(map.pointer(&[]), Err(Error::Truncated));
    let null = Pointer { buttons: Some(0), y: Axis::Relative(3), ..Pointer::default() };
    assert_eq!(pointer(&map, "00 80 03"), Some(null), "-128 is out of range");
}

#[test]
fn reports_of_qemu() {
    let mouse = map(QEMU_MOUSE);
    assert_eq!(mouse.report_len(), 4);
    assert_eq!(pointer(&mouse, "00 05 fd 00"), moved(0, 5, -3, 0));
    assert_eq!(pointer(&mouse, "00 00 00 01"), moved(0, 0, 0, 1));
    assert_eq!(pointer(&mouse, "02 00 00 ff"), moved(2, 0, 0, -1));

    let tablet = map(QEMU_TABLET);
    let to = |value| Axis::Absolute { value, min: 0, max: 0x7fff };
    let expected = Pointer { buttons: Some(1), x: to(0x7fff), y: to(0x102), wheel: 1 };
    assert_eq!(pointer(&tablet, "01 ff 7f 02 01 01"), Some(expected));
    let null = Pointer { buttons: Some(0), y: to(0), ..Pointer::default() };
    assert_eq!(pointer(&tablet, "00 00 80 00 00 00"), Some(null));
}

#[test]
fn mouse_with_a_report_id() {
    let map = map(S85_MOUSE);
    assert_eq!(map.report_len(), 4);
    assert_eq!(pointer(&map, "0a 01 fe 04"), moved(4, 1, -2, 0));
    assert_eq!(pointer(&map, "0b 01 fe 04"), None, "another report");
    assert_eq!(map.pointer(&bytes("0a 01 fe")), Err(Error::Truncated));
}

#[test]
fn joystick_is_no_mouse() {
    let joystick = map(D1_JOYSTICK);
    assert!(!joystick.has_pointer() && !joystick.has_keys());
    assert_eq!(joystick.report_len(), 4);
    assert_eq!(pointer(&joystick, "01 02 f0 04"), None);
}

#[test]
fn push_and_pop() {
    let map = map(&D1_JOYSTICK.replacen("09 04", "09 02", 1).replacen("09 bb", "09 38", 1));
    let to = |value| Axis::Absolute { value, min: -127, max: 127 };
    let expected = Pointer { buttons: Some(0b1010), x: to(1), y: to(-2), wheel: 0 };
    assert_eq!(pointer(&map, "01 fe a3 04"), Some(expected));
}

#[test]
fn many_reports_of_one_interface() {
    let map = map(MANY_REPORTS);
    assert!(map.has_keys() && map.has_pointer());
    assert_eq!(map.report_len(), 32);
    assert_eq!(pointer(&map, "02 11 05 fb 01 7f"), moved(0x11, 5, -5, 1));
    assert_eq!(map.keys(&bytes("02 11 05 fb 01 7f")), Ok(None));
    for media in ["04 e9 00", "03 81 00", "63 01"] {
        assert_eq!(map.keys(&bytes(media)), Ok(None));
        assert_eq!(map.pointer(&bytes(media)), Ok(None));
    }
    let mut report = [0; 32];
    report[0] = 6;
    report[1] = 0x02;
    for usage in [4, 5, 6, 7, 8, 9, 10, 0x64] {
        report[2 + usage / 8] |= 1 << (usage % 8);
    }
    let found = map.keys(&report).unwrap().unwrap();
    let expected = [4, 5, 6, 7, 8, 9, 10, 0x64, 0xe1];
    assert_eq!(found.keys.iter().collect::<Vec<_>>(), expected);
    assert!(!found.is_error);
    assert_eq!(map.keys(&report[..31]), Err(Error::Truncated));
}

#[test]
fn usages_of_controls() {
    let mouse = |items: &str| map(&format!("05 01 09 02 a1 01 {items} c0"));
    let sized = "15 81 25 7f 75 08 95";
    let two = mouse(&format!("09 31 09 30 {sized} 02 81 06"));
    assert_eq!((two.pointer(&[1, 2]).unwrap().unwrap()).x, Axis::Relative(2), "in their order");
    let range = mouse(&format!("19 2f 29 38 {sized} 0a 81 06"));
    let found = pointer(&range, "63 01 02 63 63 63 63 63 63 03").unwrap();
    assert_eq!((found.x, found.y, found.wheel), (Axis::Relative(1), Axis::Relative(2), 3));
    let last = mouse(&format!("09 30 {sized} 03 81 06"));
    assert_eq!(pointer(&last, "01 02 03").unwrap().x, Axis::Relative(6), "the last has the rest");
    let page = mouse(&format!("09 30 05 09 09 31 05 01 {sized} 02 81 06"));
    assert_eq!(pointer(&page, "01 02").unwrap().y, Axis::Relative(2), "the page at the main item");
    let long = mouse(&format!("05 09 0b 30 00 01 00 {sized} 01 81 06"));
    assert_eq!(pointer(&long, "09").unwrap().x, Axis::Relative(9), "a page of its own");
    let named = mouse(&format!("a9 01 09 30 09 31 a9 00 09 38 {sized} 02 81 06"));
    let found = pointer(&named, "01 02").unwrap();
    assert_eq!((found.x, found.y, found.wheel), (Axis::Relative(1), Axis::Unchanged, 2));
    let after = mouse(&format!("09 30 {sized} 01 91 02 81 06 09 31 81 06"));
    let found = pointer(&after, "01 02").unwrap();
    assert_eq!((found.x, found.y), (Axis::Unchanged, Axis::Relative(2)), "an Output ends them");
}

#[test]
fn values_across_bytes() {
    let map = map("05 01 09 02 a1 01 05 09 19 01 29 03 15 00 25 01 75 01 95 03 81 02
        05 01 09 30 09 31 16 01 f8 26 ff 07 75 0c 95 02 81 06 c0");
    assert_eq!(map.report_len(), 4);
    let packed = |x: i64, y: i64| (5 | (x & 0xfff) << 3 | (y & 0xfff) << 15) as u32;
    for (x, y) in [(1, -1), (-2047, 2047), (0x555, -0x555), (0, 1)] {
        let found = map.pointer(&packed(x, y).to_le_bytes()).unwrap();
        assert_eq!(found, moved(5, x as i32, y as i32, 0));
    }
    let wide = self::map(
        "05 01 09 02 a1 01 75 07 95 01 81 01 09 30 17 01 00 00 80 27 ff ff ff 7f 75 20 81 06 c0",
    );
    let packed = |x: i32| ((x as u32 as u64) << 7).to_le_bytes();
    for x in [i32::MAX, -i32::MAX, 0x1234_5678, -1] {
        let found = wide.pointer(&packed(x)[..5]).unwrap().unwrap();
        assert_eq!(found.x, Axis::Relative(x));
    }
    assert_eq!(wide.pointer(&packed(1)[..4]), Err(Error::Truncated));
}

#[test]
fn arrays_with_a_list_of_usages() {
    let map = map("05 01 09 06 a1 01 05 07 09 29 09 04 09 05 05 0c 0b 09 00 07 00 05 07 09 e1
        15 01 25 05 75 04 95 02 81 00 c0");
    assert_eq!(keys(&map, "21"), [0x04, 0x29]);
    assert_eq!(keys(&map, "43"), [0x05, 0x09]);
    assert_eq!(keys(&map, "65"), [0xe1], "6 is past the maximum");
    assert_eq!(keys(&map, "00"), []);
    let buttons = self::map("05 01 09 02 a1 01 05 09 19 01 29 05 15 01 25 05 75 08 95 02 81 00 c0");
    assert_eq!(buttons.pointer(&[5, 1]).unwrap().unwrap().buttons, Some(0b10001));
}

#[test]
fn array_of_values_with_a_sign() {
    let map = |size: &str| {
        let usages = "09 04 09 06 09 08 15 ff 25 01";
        map(&format!("05 01 09 06 a1 01 05 07 {usages} 75 {size} 95 01 81 00 c0"))
    };
    let two = map("02");
    let found = [0, 1, 2, 3].map(|value| two.keys(&[value]).unwrap().unwrap().keys.iter().next());
    assert_eq!(found, [Some(6), Some(8), None, Some(4)]);
    assert_eq!(keys(&map("01"), "01"), [4], "one bit is 0 or -1, never 1");
}

#[test]
fn sums_stop_at_their_ends() {
    let long = "17 01 00 00 80 27 ff ff ff 7f 75 20 95 01";
    let fields = "09 38 81 06 ".repeat(3) + &"09 30 81 06 ".repeat(3);
    let map = map(&format!("05 01 09 02 a1 01 {long} {fields} c0"));
    let sum = |values: [i32; 3]| {
        let report = [values, values].concat();
        let report: Vec<_> = report.iter().flat_map(|value| value.to_le_bytes()).collect();
        let pointer = map.pointer(&report).unwrap().unwrap();
        assert_eq!(pointer.x, Axis::Relative(pointer.wheel));
        pointer.wheel
    };
    assert_eq!(sum([i32::MAX, 1, -2]), i32::MAX - 2);
    assert_eq!(sum([-i32::MAX, -i32::MAX, 1]), i32::MIN + 1);
}

#[test]
fn constants_are_not_read() {
    let axes = "09 30 09 31 15 81 25 7f 75 08 95 02";
    assert!(map(&format!("05 01 09 02 a1 01 {axes} 81 06 c0")).has_pointer());
    assert!(!map(&format!("05 01 09 02 a1 01 {axes} 81 07 c0")).has_pointer());
}

#[test]
fn pop_brings_the_page_back() {
    let map = map("05 01 09 02 a1 01 15 81 25 7f 75 08 95 01 a4 05 09 b4 09 30 81 06 c0");
    assert_eq!(pointer(&map, "07").unwrap().x, Axis::Relative(7));
}

#[test]
fn states_in_a_bitmap_are_no_keys() {
    let map = map("05 01 09 06 a1 01 05 07 19 00 29 07 15 00 25 01 75 01 95 08 81 02 c0");
    let found = map.keys(&[0b0001_1110]).unwrap().unwrap();
    assert_eq!(found.keys.iter().collect::<Vec<_>>(), [4]);
    assert!(!found.is_error);
}

#[test]
fn report_that_comes_back() {
    let map = map("05 01 09 02 a1 01 15 81 25 7f 75 08 95 01
        85 01 09 30 81 06 85 02 09 38 81 06 85 01 09 31 81 06 c0");
    assert_eq!(map.report_len(), 3);
    let found = pointer(&map, "01 05 06").unwrap();
    assert_eq!((found.x, found.y, found.wheel), (Axis::Relative(5), Axis::Relative(6), 0));
    let found = pointer(&map, "02 05 06").unwrap();
    assert_eq!((found.x, found.y, found.wheel), (Axis::Unchanged, Axis::Unchanged, 5));
}

#[test]
fn collections() {
    let keys = "05 07 19 04 29 0b 15 00 25 01 75 01 95 08 81 02";
    let has = |hex: String| map(&hex).has_keys();
    assert!(has(format!("05 01 09 07 a1 01 {keys} c0")), "a keypad");
    assert!(!has(format!("05 01 09 06 a1 00 {keys} c0")), "not an application");
    assert!(!has(format!("05 0c 09 06 a1 01 {keys} c0")), "another page");
    assert!(!has(format!("05 01 09 06 a1 01 c0 {keys}")), "outside");
    assert!(!has(format!("05 01 09 06 a1 01 a1 80 a1 01 {keys} c0 c0 c0")), "a vendor's");
    assert!(has(format!("05 01 09 06 a1 01 a1 80 a1 01 c0 c0 {keys} c0")), "after one");
    assert!(has(format!("05 01 09 06 a1 01 09 77 a1 02 {keys} c0 c0")));
    let after = map(&format!("05 01 09 06 a1 01 a1 80 {keys} c0 {keys} c0"));
    assert_eq!(self::keys(&after, "ff 01"), [4], "its bits count");
}

#[test]
fn descriptors_that_are_cut_or_unbalanced() {
    let all = bytes(E6_KEYBOARD);
    for len in 1..all.len() {
        let found = ReportMap::parse(&all[..len]);
        assert!(matches!(found, Err(Error::Truncated | Error::Unbalanced)) || len < 6, "{len}");
    }
    assert_eq!(ReportMap::parse(&[]).map(|map| map.has_keys() || map.has_pointer()), Ok(false));
    assert_eq!(error("c0"), Some(Error::Unbalanced));
    assert_eq!(error("a1 01 c0 c0"), Some(Error::Unbalanced));
    assert_eq!(error("b4"), Some(Error::Unbalanced));
    assert_eq!(error("a4 b4 b4"), Some(Error::Unbalanced));
    assert_eq!(error("27 00 00 00"), Some(Error::Truncated));
    assert_eq!(error("fe"), Some(Error::Truncated));
    assert_eq!(error("fe 02 00 01"), Some(Error::Truncated));
    assert_eq!(error("fe 02 00 c0 c0"), None, "a long item is passed over");
    assert_eq!(error(&"a4 ".repeat(STACK_MAX)), None);
    assert_eq!(error(&"a4 ".repeat(STACK_MAX + 1)), Some(Error::TooLarge));
}

#[test]
fn descriptors_with_bad_values() {
    assert_eq!(error("85 00"), Some(Error::BadValue));
    assert_eq!(error("86 00 01"), Some(Error::BadValue));
    assert_eq!(error("07 00 00 01 00"), Some(Error::BadValue));
    assert_eq!(error("75 08 95 01 81 01 85 01"), Some(Error::BadValue), "an ID after a report");
    assert_eq!(error("a4 85 01 b4 75 08 95 01 81 01"), Some(Error::BadValue));
    for bad in
        ["19 05 29 04", "29 04 19 05", "19 04 2b 05 00 07 00", "1b 04 00 07 00 2b 05 00 08 00"]
    {
        let inside = |start, flags: &str| {
            let sizes = "15 00 25 01 75 01 95 08";
            error(&format!("05 01 {start} a1 01 05 07 {sizes} {bad} {flags} c0"))
        };
        assert_eq!(inside("09 06", "81 02"), Some(Error::BadValue), "{bad}");
        assert_eq!(inside("09 06", "81 01"), None, "a constant");
        assert_eq!(inside("09 06", "91 02"), None, "an Output");
        assert_eq!(inside("09 80", "81 02"), None, "a collection that isn't read");
        assert_eq!(inside("09 06", "91 02 19 04 29 0b 81 02"), None, "it ends with its item");
    }
    let range = |min, max| {
        error(&format!(
            "05 01 09 06 a1 01 05 07 19 04 29 0b 15 {min} 25 {max} 75 08 95 01 81 02 c0"
        ))
    };
    assert_eq!(range("05", "04"), Some(Error::BadValue));
    assert_eq!(range("ff", "fe"), Some(Error::BadValue));
    assert_eq!(range("05", "ff"), None, "255");
}

#[test]
fn sizes_of_reports() {
    let of = |size: &str, count: &str| error(&format!("77 {size} 97 {count} 81 01"));
    assert_eq!(of("08 00 00 00", "00 04 00 00"), None);
    assert_eq!(of("08 00 00 00", "01 04 00 00"), Some(Error::TooLarge));
    assert_eq!(of("ff ff ff ff", "ff ff ff ff"), Some(Error::TooLarge));
    assert_eq!(of("00 00 00 00", "ff ff ff ff"), None);
    assert_eq!(of("ff ff ff ff", "00 00 00 00"), None);
    assert_eq!(error("85 01 75 08 96 ff 03 81 01"), None);
    assert_eq!(error("85 01 75 08 96 00 04 81 01"), Some(Error::TooLarge), "with its ID");
    assert_eq!(map("85 01 75 08 96 ff 03 81 01").report_len(), REPORT_MAX);
    let long = [0x05, 0x01].repeat(REPORT_DESCRIPTOR_MAX / 2);
    assert!(ReportMap::parse(&long).is_ok());
    assert_eq!(ReportMap::parse(&[&long[..], &[0xc0]].concat()), Err(Error::TooLarge));
}

#[test]
fn limits_of_a_map() {
    let start = "05 01 09 06 a1 01 05 07 15 00 25 01 75 01 95 01";
    let fields = |count: usize| error(&format!("{start} {} c0", "09 04 81 02 ".repeat(count)));
    assert_eq!(fields(FIELDS_MAX), None);
    assert_eq!(fields(FIELDS_MAX + 1), Some(Error::TooLarge));
    let reports = |count: usize| {
        let each = (1..=count).map(|id| format!("85 {id:02x} 09 04 81 02 "));
        error(&format!("{start} {} c0", each.collect::<String>()))
    };
    assert_eq!(reports(KEY_REPORTS_MAX), None);
    assert_eq!(reports(KEY_REPORTS_MAX + 1), Some(Error::TooLarge));

    let usages = |count: usize| "0a 00 03 0a 02 03 ".repeat(count / 2);
    let cut = |count: usize| {
        let usages = usages(count);
        map(&format!("05 01 09 02 a1 01 {usages} 09 30 15 81 25 7f 75 08 95 7f 81 06 c0"))
    };
    assert!(cut(USAGES_MAX - 2).has_pointer());
    assert!(!cut(USAGES_MAX).has_pointer());
}

/// 63 usages that mean nothing here, then others, for one-byte or one-bit controls.
#[test]
fn usages_that_do_not_fit() {
    let others =
        |count: u8| (0..count).map(|at| format!("0b {:02x} 00 0c 00 ", 2 * at)).collect::<String>();
    let others = others(USAGES_MAX as u8 - 1);
    let x =
        map(&format!("05 01 09 02 a1 01 {others} 09 30 09 38 15 81 25 7f 75 08 95 43 81 06 c0"));
    let mut report = [1; 0x43];
    report[63] = 9;
    let expected = Pointer { x: Axis::Relative(9), ..Pointer::default() };
    assert_eq!(x.pointer(&report), Ok(Some(expected)), "the last that fits doesn't take the rest");

    let few = "15 00 25 01 75 01 95 42";
    let keys = map(&format!("05 01 09 06 a1 01 05 07 {others} 09 04 09 10 09 05 {few} 81 02 c0"));
    let found = keys.keys(&[0xff; 9]).unwrap().unwrap().keys.iter().collect::<Vec<_>>();
    assert_eq!(found, [4], "none after one that is left out");
}
