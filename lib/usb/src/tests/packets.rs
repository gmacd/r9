use std::vec::Vec;

use crate::{Packets, ReportMap};

/// Keys with the ID 1, in 9 bytes, and a mouse with the ID 2, in 8.
fn map() -> ReportMap {
    let descriptor = super::bytes(
        "05 01 09 06 a1 01 85 01 05 07 19 e0 29 e7 15 00 25 01 75 01 95 08 81 02 \
         95 07 75 08 25 65 19 00 29 65 81 00 c0 \
         05 01 09 02 a1 01 85 02 05 09 19 01 29 08 15 00 25 01 75 01 95 08 81 02 \
         05 01 09 30 09 31 16 01 80 26 ff 7f 75 10 95 02 81 06 75 08 95 02 81 01 c0",
    );
    ReportMap::parse(&descriptor).unwrap()
}

/// Give `packets` one of `bytes`, and return the report.
fn add(packets: &mut Packets, bytes: &[u8]) -> Option<Vec<u8>> {
    packets.room()[..bytes.len()].copy_from_slice(bytes);
    packets.add(&map(), bytes.len()).map(<[u8]>::to_vec)
}

#[test]
fn a_report_ends_where_its_own_length_does() {
    let mut packets = Packets::new(8);
    let keys = [1, 0, 4, 0, 0, 0, 0, 0, 0];
    for _ in 0..2 {
        assert_eq!(add(&mut packets, &keys[..8]), None);
        assert_eq!(add(&mut packets, &keys[8..]), Some(keys.to_vec()));
        // This one fills its packet, and no other packet says that it is done.
        let mouse = [2, 0, 1, 0, 1, 0, 0, 0];
        assert_eq!(add(&mut packets, &mouse), Some(mouse.to_vec()));
    }
}

#[test]
fn a_short_packet_ends_any_report() {
    let mut packets = Packets::new(8);
    assert_eq!(add(&mut packets, &[]), None);
    assert_eq!(add(&mut packets, &[1; 5]), Some([1; 5].to_vec()));
    assert_eq!(add(&mut packets, &[1; 8]), None);
    assert_eq!(add(&mut packets, &[]), Some([1; 8].to_vec()));
    // An ID that isn't described has no length to wait for.
    assert_eq!(add(&mut packets, &[9; 8]), Some([9; 8].to_vec()));
    assert_eq!(add(&mut packets, &[1; 8]), None);
    packets.clear();
    assert_eq!(add(&mut packets, &[2; 8]), Some([2; 8].to_vec()));
}

#[test]
fn there_is_room_for_whatever_comes() {
    let mut packets = Packets::new(1024);
    for _ in 0..5 {
        assert!(packets.room().len() >= 1024);
        add(&mut packets, &[1; 1024]);
    }
}
