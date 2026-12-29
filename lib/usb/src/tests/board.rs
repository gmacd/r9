//! What the devices of a Pi 500+ said of themselves, and reports as they describe them.

use std::vec::Vec;

use super::bytes;
use crate::*;

/// The device descriptor of the keyboard that is built into the Pi 500+.
const KEYBOARD_DEVICE: &str = "\
    12 01 00 02 00 00 00 40 8a 2e 11 00 11 01 01 02 00 01";

/// Its configuration: keys in the boot protocol, and all else.
const KEYBOARD_CONFIGURATION: &str = "\
    09 02 3b 00 02 01 00 a0 fa 09 04 00 00 01 03 01 01 00 09 21 11 01 00 01 \
    22 44 00 07 05 81 03 08 00 01 09 04 01 00 01 03 00 00 00 09 21 11 01 00 \
    01 22 6d 00 07 05 82 03 20 00 01";

/// What it says of the reports of its first interface.
const KEYBOARD_REPORT_0: &str = "\
    05 01 09 06 a1 01 05 07 19 e0 29 e7 15 00 25 01 95 08 75 01 81 02 95 01 \
    75 08 81 01 05 07 19 00 29 ff 15 00 26 ff 00 95 06 75 08 81 00 05 08 19 \
    01 29 05 15 00 25 01 95 05 75 01 91 02 95 01 75 03 91 01 c0";

/// And of its second: power keys, media keys, and a bit for each key.
const KEYBOARD_REPORT_1: &str = "\
    05 01 09 80 a1 01 85 03 19 01 2a b7 00 15 01 26 b7 00 95 01 75 10 81 00 \
    c0 05 0c 09 01 a1 01 85 04 19 01 2a a0 02 15 01 26 a0 02 95 01 75 10 81 \
    00 c0 05 01 09 06 a1 01 85 06 05 07 19 e0 29 e7 15 00 25 01 95 08 75 01 \
    81 02 05 07 19 00 29 ef 15 00 25 01 95 f0 75 01 81 02 05 08 19 01 29 05 \
    95 05 75 01 91 02 95 01 75 03 91 01 c0";

/// The configuration of a mouse, 1e7d:2e22, which has a keyboard too.
const MOUSE_CONFIGURATION: &str = "\
    09 02 3b 00 02 01 00 a0 64 09 04 00 00 01 03 01 02 00 09 21 00 01 00 01 \
    22 e8 00 07 05 81 03 08 00 01 09 04 01 00 01 03 00 01 00 09 21 11 01 00 \
    01 22 3f 00 07 05 82 03 08 00 01";

/// What it says of its movement, and of much that is its own.
const MOUSE_REPORT_0: &str = "\
    05 01 09 02 a1 01 85 01 09 01 a1 00 05 09 19 01 29 05 15 00 25 01 95 05 \
    75 01 81 02 75 03 95 01 81 03 05 01 09 30 09 31 16 00 80 26 ff 7f 95 02 \
    75 10 81 06 09 38 15 81 25 7f 75 08 95 01 81 06 05 0c 0a 38 02 81 06 c0 \
    c0 05 0c 09 01 a1 01 85 02 19 00 2a 3c 02 15 00 26 3c 02 95 01 75 10 81 \
    00 c0 05 0a 09 00 a1 01 85 03 19 00 29 00 15 00 25 00 95 04 75 08 81 00 \
    c0 05 0b 09 00 a1 01 85 04 19 00 29 00 15 00 25 00 95 02 75 08 b1 01 85 \
    05 95 02 b1 01 85 06 95 2a b1 01 85 07 95 4c b1 01 85 08 96 21 08 b1 01 \
    85 09 95 05 b1 01 85 0a 95 07 b1 01 85 0c 95 03 b1 01 85 0d 96 03 04 b1 \
    01 85 0e 95 02 b1 01 85 0f 95 05 b1 01 85 10 95 0f b1 01 85 1a 96 04 04 \
    b1 01 85 1b 96 01 04 b1 01 85 1c 95 02 b1 01 c0";

/// What it says of its keys.
const MOUSE_REPORT_1: &str = "\
    05 01 09 06 a1 01 05 07 19 e0 29 e7 15 00 25 01 75 01 95 08 81 02 95 01 \
    75 08 81 01 95 05 75 01 05 08 19 01 29 05 91 02 95 01 75 03 91 01 95 06 \
    75 08 15 00 25 65 05 07 19 00 29 65 81 00 c0";

fn map(descriptor: &str) -> ReportMap {
    ReportMap::parse(&bytes(descriptor)).unwrap()
}

/// The size of the packets of each interface, and whether what it says of its reports is as
/// long as `descriptors` are.
fn packet_sizes(configuration: &str, descriptors: [&str; 2]) -> Vec<u16> {
    let configuration = bytes(configuration);
    let interfaces = Configuration::parse(&configuration).unwrap().interfaces();
    interfaces
        .zip(descriptors)
        .map(|(interface, descriptor)| {
            let len = interface.hid().unwrap().unwrap().report_descriptor_len;
            assert_eq!(usize::from(len), bytes(descriptor).len());
            interface.interrupt_in().unwrap().max_packet_size
        })
        .collect()
}

/// The report that `packet` ends by itself.
fn whole(map: &ReportMap, max_packet_size: u16, packet: &[u8]) -> Vec<u8> {
    let mut packets = Packets::new(max_packet_size);
    packets.room()[..packet.len()].copy_from_slice(packet);
    packets.add(map, packet.len()).unwrap().to_vec()
}

fn keys_down(map: &ReportMap, report: &[u8]) -> Vec<u8> {
    let mut keyboard = Keyboard::new();
    keyboard.update(map, report).unwrap();
    keyboard.down().iter().collect()
}

#[test]
fn keyboard_describes_itself() {
    let device = Device::parse(&bytes(KEYBOARD_DEVICE)).unwrap();
    assert_eq!((device.vendor, device.product), (0x2e8a, 0x11));
    let sizes = packet_sizes(KEYBOARD_CONFIGURATION, [KEYBOARD_REPORT_0, KEYBOARD_REPORT_1]);
    assert_eq!(sizes, [8, 32]);
    let configuration = bytes(KEYBOARD_CONFIGURATION);
    let interfaces = Configuration::parse(&configuration).unwrap().interfaces();
    assert!(interfaces.map(|interface| interface.is_boot_keyboard()).eq([true, false]));
}

#[test]
fn keyboard_types_on_its_first_interface() {
    let map = map(KEYBOARD_REPORT_0);
    let report = whole(&map, 8, &[0x02, 0, 0x04, 0x05, 0, 0, 0, 0]);
    assert_eq!(keys_down(&map, &report), [0x04, 0x05, 0xe1]);
}

/// The report with a bit for each key fills one packet, and is whole with it.
#[test]
fn keyboard_types_on_its_second_interface() {
    let map = map(KEYBOARD_REPORT_1);
    let mut packet = [0; 32];
    packet[0] = 6;
    packet[1] = 0x02;
    packet[2] = 1 << 4 | 1 << 5;
    packet[2 + 0x52 / 8] = 1 << (0x52 % 8);
    let report = whole(&map, 32, &packet);
    assert_eq!(keys_down(&map, &report), [0x04, 0x05, 0x52, 0xe1]);
}

/// Media and power keys come between, and leave the keys that are down as they are.
#[test]
fn keyboard_keeps_its_keys_over_other_reports() {
    let map = map(KEYBOARD_REPORT_1);
    let mut keyboard = Keyboard::new();
    let mut packet = [0; 32];
    packet[0] = 6;
    packet[2] = 1 << 4;
    keyboard.update(&map, &packet).unwrap();
    for other in [[3, 0x81, 0], [4, 0xe9, 0]] {
        let report = whole(&map, 32, &other);
        assert_eq!(keyboard.update(&map, &report).unwrap().count(), 0);
    }
    assert!(keyboard.down().iter().eq([0x04]));
}

#[test]
fn mouse_describes_itself() {
    let sizes = packet_sizes(MOUSE_CONFIGURATION, [MOUSE_REPORT_0, MOUSE_REPORT_1]);
    assert_eq!(sizes, [8, 8]);
    assert!(map(MOUSE_REPORT_0).has_pointer() && !map(MOUSE_REPORT_0).has_keys());
    assert!(map(MOUSE_REPORT_1).has_keys() && !map(MOUSE_REPORT_1).has_pointer());
}

/// A report of movement fills one packet, and is whole with it.
#[test]
fn mouse_moves() {
    let map = map(MOUSE_REPORT_0);
    let report = whole(&map, 8, &[1, 0x05, 0x2c, 0x01, 0xfe, 0xff, 0xff, 0]);
    let expected =
        Pointer { buttons: Some(0b101), x: Axis::Relative(300), y: Axis::Relative(-2), wheel: -1 };
    assert_eq!(map.pointer(&report), Ok(Some(expected)));
}

#[test]
fn mouse_types() {
    let map = map(MOUSE_REPORT_1);
    let report = whole(&map, 8, &[0x01, 0, 0x04, 0, 0, 0, 0, 0]);
    assert_eq!(keys_down(&map, &report), [0x04, 0xe0]);
}
