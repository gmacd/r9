//! Descriptors, hubs and requests.

use std::vec;
use std::vec::Vec;

use super::bytes;
use super::samples::*;
use crate::*;

/// The interface at `index` of a configuration that is sound.
fn interface(configuration: &[u8], index: usize) -> Interface<'_> {
    Configuration::parse(configuration).unwrap().interfaces().nth(index).unwrap()
}

#[test]
fn device_of_the_specification() {
    let device = bytes(E1_DEVICE);
    let expected = Device {
        usb_version: 0x100,
        class: 0,
        subclass: 0,
        protocol: 0,
        max_packet_size0: 8,
        vendor: 0xffff,
        product: 1,
        version: 0x100,
        manufacturer_name: 4,
        product_name: 0x0e,
        serial_number: 0x30,
        configurations: 1,
    };
    assert_eq!(Device::parse(&device), Ok(expected));
    assert_eq!(max_packet_size0(&device[..8]), Ok(8));
    for len in 0..device.len() {
        assert_eq!(Device::parse(&device[..len]), Err(Error::Truncated), "{len}");
    }
    for len in 0..8 {
        assert_eq!(max_packet_size0(&device[..len]), Err(Error::Truncated), "{len}");
    }
}

#[test]
fn device_with_wrong_bytes() {
    let good = bytes(QEMU_KEYBOARD_DEVICE);
    assert_eq!(Device::parse(&good).map(|device| (device.vendor, device.product)), Ok((0x627, 1)));
    let with = |at: usize, value| {
        let mut device = good.clone();
        device[at] = value;
        (Device::parse(&device), max_packet_size0(&device))
    };
    assert_eq!(with(0, 17), (Err(Error::BadLength), Err(Error::BadLength)));
    assert_eq!(with(0, 1), (Err(Error::BadLength), Err(Error::BadLength)));
    assert_eq!(with(1, 2), (Err(Error::WrongKind), Err(Error::WrongKind)));
    for size in 0..=255 {
        let expected =
            if [8, 16, 32, 64].contains(&size) { Ok(size) } else { Err(Error::BadValue) };
        assert_eq!(with(7, size).1, expected);
        assert_eq!(with(7, size).0.map(|device| device.max_packet_size0), expected);
    }
    let longer = [&[20], &good[1..], &[1, 2]].concat();
    assert_eq!(Device::parse(&longer), Device::parse(&good));
    assert_eq!(max_packet_size0(&longer[..8]), Ok(8));
}

#[test]
fn configuration_of_the_specification() {
    let all = bytes(E2_CONFIGURATION);
    assert_eq!(all.len(), 0x3b);
    assert_eq!(Configuration::total_len(&all[..9]), Ok(0x3b));
    let configuration = Configuration::parse(&all).unwrap();
    assert_eq!((configuration.value, configuration.name), (1, 0));
    assert_eq!(configuration.max_power_ma, 100);
    assert!(configuration.can_wake_host && !configuration.is_self_powered);

    let interfaces: Vec<_> = configuration.interfaces().collect();
    assert_eq!(interfaces.len(), 2);
    let [keyboard, mouse] = interfaces[..] else { panic!() };
    assert!(keyboard.is_boot_keyboard() && !keyboard.is_boot_mouse());
    assert!(mouse.is_boot_mouse() && !mouse.is_boot_keyboard());
    assert_eq!((keyboard.number, mouse.number), (0, 1));
    let hid = |report_descriptor_len| Hid { version: 0x101, country: 0, report_descriptor_len };
    assert_eq!(keyboard.hid(), Ok(Some(hid(0x3f))));
    assert_eq!(mouse.hid(), Ok(Some(hid(0x32))));
    let endpoint = |number| Endpoint {
        number,
        direction: Direction::In,
        transfer: Transfer::Interrupt,
        max_packet_size: 8,
        additional_transactions: 0,
        interval: 10,
    };
    assert_eq!(keyboard.endpoints().collect::<Vec<_>>(), [endpoint(1)]);
    assert_eq!(mouse.interrupt_in(), Some(endpoint(2)));
    assert_eq!(endpoint(2).address(), 0x82);

    for len in 0..all.len() {
        assert_eq!(Configuration::parse(&all[..len]), Err(Error::Truncated), "{len}");
    }
    let more = [&all[..], &[0, 0, 0]].concat();
    assert_eq!(Configuration::parse(&more), Ok(configuration));
}

#[test]
fn configuration_with_many_interfaces() {
    let mut all = bytes(MANY_CONFIGURATION);
    assert_eq!(all.len(), 0x63);
    let read = |all: &[u8]| {
        let configuration = Configuration::parse(all).unwrap();
        configuration
            .interfaces()
            .map(|it| (it.number, it.alternate, it.hid().unwrap().unwrap(), it.endpoints().count()))
            .map(|(number, alternate, hid, count)| {
                (number, alternate, hid.report_descriptor_len, count)
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(read(&all), [(0, 0, 0x3f, 1), (1, 0, 0xa8, 1), (2, 0, 0x22, 2)]);
    let association = interface(&all, 0).descriptors().last().unwrap();
    assert_eq!(association.kind, kind::INTERFACE_ASSOCIATION);
    let last = interface(&all, 2);
    assert_eq!(last.endpoints().map(|it| it.address()).collect::<Vec<_>>(), [0x83, 0x04]);
    assert_eq!(last.interrupt_in().map(|it| it.address()), Some(0x83));

    all[4] = 200;
    all[9 + 4] = 0;
    assert_eq!(read(&all).len(), 3, "the counts of a device are not believed");
}

#[test]
fn configurations_of_qemu() {
    let keyboard = bytes(QEMU_KEYBOARD_CONFIGURATION);
    assert!(interface(&keyboard, 0).is_boot_keyboard());
    let mouse = bytes(QEMU_MOUSE_CONFIGURATION);
    let mouse = interface(&mouse, 0);
    assert!(mouse.is_boot_mouse());
    let hid = mouse.hid().unwrap().unwrap();
    assert_eq!((hid.version, hid.report_descriptor_len), (1, 52));
    let hub = bytes(QEMU_HUB_CONFIGURATION);
    let configuration = Configuration::parse(&hub).unwrap();
    assert!(configuration.is_self_powered && configuration.can_wake_host);
    let hub = interface(&hub, 0);
    assert_eq!((hub.class, hub.hid()), (CLASS_HUB, Ok(None)));
    assert_eq!(hub.interrupt_in().map(|it| (it.max_packet_size, it.interval)), Some((2, 255)));
}

#[test]
fn configuration_with_wrong_bytes() {
    let good = bytes(E2_CONFIGURATION);
    let with = |changes: &[(usize, u8)]| {
        let mut all = good.clone();
        for &(at, value) in changes {
            all[at] = value;
        }
        Configuration::parse(&all).err()
    };
    assert_eq!(with(&[]), None);
    assert_eq!(with(&[(1, 4)]), Some(Error::WrongKind));
    assert_eq!(with(&[(0, 8)]), Some(Error::BadLength));
    assert_eq!(with(&[(2, 8)]), Some(Error::BadLength), "less than its own length");
    assert_eq!(with(&[(0, 60)]), Some(Error::BadLength));
    assert_eq!(with(&[(2, 0x3a)]), Some(Error::Truncated));
    assert_eq!(with(&[(9, 0)]), Some(Error::BadLength), "would never end");
    assert_eq!(with(&[(9, 1)]), Some(Error::BadLength));
    assert_eq!(with(&[(9, 8), (17, 10)]), Some(Error::BadLength), "a short interface");
    assert_eq!(with(&[(18, 0xff)]), Some(Error::Truncated));
    assert_eq!(with(&[(27, 6), (33, 26)]), Some(Error::BadLength), "a short endpoint");
    assert_eq!(with(&[(29, 0x80)]), Some(Error::BadValue), "endpoint 0");

    let mut all = good.clone();
    all.insert(9 + 9, 0xaa);
    all[9] = 10;
    all[2] += 1;
    let configuration = Configuration::parse(&all).unwrap();
    assert_eq!(configuration.interfaces().count(), 2, "a longer interface is read as usual");
    assert!(configuration.interfaces().all(|it| it.endpoints().count() == 1));
}

#[test]
fn configuration_with_a_longer_head() {
    let mut all = bytes(E2_CONFIGURATION);
    all.insert(9, 0xaa);
    (all[0], all[2]) = (10, 0x3c);
    assert_eq!(Configuration::total_len(&all[..9]), Ok(0x3c));
    assert_eq!(Configuration::total_len(&all[..8]), Err(Error::Truncated));
    assert_eq!(Configuration::parse(&all).unwrap().interfaces().count(), 2);
}

#[test]
fn alternate_settings_and_a_late_hid_descriptor() {
    let all = bytes(
        "09 02 32 00 01 01 00 a0 32
        09 04 00 00 00 03 00 00 00
        09 04 00 03 01 03 01 01 00  07 05 81 03 08 00 0a  09 21 11 01 00 01 22 3f 00
        07 24 01 02 03 04 05",
    );
    let first = interface(&all, 0);
    assert_eq!((first.number, first.alternate, first.interrupt_in()), (0, 0, None));
    assert_eq!(first.hid(), Ok(None));
    let second = interface(&all, 1);
    assert_eq!((second.number, second.alternate), (0, 3));
    assert_eq!(second.hid().unwrap().unwrap().report_descriptor_len, 0x3f);
    assert_eq!(second.interrupt_in().unwrap().number, 1);
    assert_eq!(second.descriptors().count(), 3);
}

#[test]
fn additional_transactions() {
    let mut all = bytes(QEMU_KEYBOARD_CONFIGURATION);
    for (high, more) in [(0x04, 0), (0x0c, 1), (0x14, 2), (0x1c, 3), (0xe4, 0)] {
        (all[31], all[32]) = (0, high);
        let endpoint = interface(&all, 0).interrupt_in().unwrap();
        assert_eq!((endpoint.max_packet_size, endpoint.additional_transactions), (0x400, more));
    }
}

#[test]
fn periods() {
    let endpoint = |transfer, interval| Endpoint {
        number: 1,
        direction: Direction::In,
        transfer,
        max_packet_size: 0x400,
        additional_transactions: 0,
        interval,
    };
    let interrupt = |speed, interval| endpoint(Transfer::Interrupt, interval).period(speed);
    let cases = [
        (Speed::Low, [8, 8, 80, 128, 136, 2040]),
        (Speed::Full, [8, 8, 80, 128, 136, 2040]),
        (Speed::High, [1, 1, 512, 32768, 32768, 32768]),
    ];
    for (speed, expected) in cases {
        let found = [0, 1, 10, 16, 17, 255].map(|interval| interrupt(speed, interval).unwrap());
        assert_eq!(found, expected, "{speed:?}");
    }
    let isochronous = |speed, interval| endpoint(Transfer::Isochronous, interval).period(speed);
    assert_eq!([0, 1, 4, 255].map(|it| isochronous(Speed::High, it)), [1, 1, 8, 32768].map(Some));
    assert_eq!([0, 1, 4, 255].map(|it| isochronous(Speed::Full, it)), [8, 8, 64, 262144].map(Some));
    assert_eq!(isochronous(Speed::Low, 1), None);
    for transfer in [Transfer::Control, Transfer::Bulk] {
        assert_eq!(endpoint(transfer, 1).period(Speed::High), None);
        assert_eq!(endpoint(transfer, 1).bytes_per_period(Speed::High), None);
    }

    let bytes = |speed, max_packet_size, additional_transactions| {
        let endpoint = endpoint(Transfer::Interrupt, 1);
        Endpoint { max_packet_size, additional_transactions, ..endpoint }.bytes_per_period(speed)
    };
    assert_eq!(
        [0, 1, 2, 3].map(|it| bytes(Speed::High, 1024, it).unwrap()),
        [1024, 2048, 3072, 3072]
    );
    assert_eq!(bytes(Speed::High, 2047, 3), Some(6141));
    assert_eq!(bytes(Speed::Full, 64, 2), Some(64));
    assert_eq!(bytes(Speed::Low, 0, 0), Some(0));
}

#[test]
fn endpoint_attributes() {
    let mut all = bytes(QEMU_KEYBOARD_CONFIGURATION);
    all[27..].copy_from_slice(&[7, 5, 0x7f, 0xfd, 0x00, 0xfc, 4]);
    let endpoint = interface(&all, 0).endpoints().next().unwrap();
    let expected = Endpoint {
        number: 15,
        direction: Direction::Out,
        transfer: Transfer::Isochronous,
        max_packet_size: 0x400,
        additional_transactions: 3,
        interval: 4,
    };
    assert_eq!(endpoint, expected);
    assert_eq!(interface(&all, 0).interrupt_in(), None);
    for (bits, transfer) in [(0, Transfer::Control), (2, Transfer::Bulk), (3, Transfer::Interrupt)]
    {
        all[30] = bits;
        assert_eq!(interface(&all, 0).endpoints().next().unwrap().transfer, transfer);
    }
}

#[test]
fn hid_descriptors() {
    let two = bytes("0c 21 11 01 20 02 23 07 00 22 34 12");
    let expected = Hid { version: 0x111, country: 32, report_descriptor_len: 0x1234 };
    assert_eq!(Hid::parse(&two), Ok(expected));
    let error = |hex: &str| Hid::parse(&bytes(hex)).err();
    assert_eq!(
        error("09 21 11 01 00 02 22 3f 00"),
        Some(Error::BadLength),
        "two in the room of one"
    );
    assert_eq!(error("09 21 11 01 00 ff 22 3f 00"), Some(Error::BadLength));
    assert_eq!(error("09 21 11 01 00 00 22 3f 00"), Some(Error::BadValue), "none");
    assert_eq!(error("09 21 11 01 00 01 23 3f 00"), Some(Error::BadValue), "no report descriptor");
    assert_eq!(error("08 21 11 01 00 01 22 3f"), Some(Error::BadLength));
    assert_eq!(error("09 22 11 01 00 01 22 3f 00"), Some(Error::WrongKind));
}

#[test]
fn strings() {
    let languages = bytes("04 03 09 04");
    let languages = StringDescriptor::parse(&languages).unwrap();
    assert_eq!(languages.languages().collect::<Vec<_>>(), [0x409]);
    let maker = bytes("0a 03 41 00 43 00 4d 00 45 00 00 00");
    let text = |bytes: &[u8]| StringDescriptor::parse(bytes).map(|it| it.chars().collect());
    assert_eq!(text(&maker), Ok(std::string::String::from("ACME")));
    let odd = bytes("0e 03 1b 00 00 d8 3d d8 00 de a3 00 0a 00");
    assert_eq!(text(&odd).unwrap(), "\u{fffd}\u{fffd}\u{1f600}£\u{fffd}");
    assert_eq!(text(&bytes("02 03")).unwrap(), "");
    assert_eq!(text(&bytes("03 03 41")), Err(Error::BadLength));
    assert_eq!(text(&bytes("04 03 41")), Err(Error::Truncated));
    assert_eq!(text(&bytes("04 02 41 00")), Err(Error::WrongKind));
}

#[test]
fn descriptors_end_at_an_error() {
    let list = bytes("02 77 03 78 01 00 55 02 79");
    let found: Vec<_> = Descriptors::new(&list).collect();
    assert_eq!(found.len(), 3);
    assert_eq!(found[0], Ok(Descriptor { kind: 0x77, bytes: &[2, 0x77] }));
    assert_eq!(found[1], Ok(Descriptor { kind: 0x78, bytes: &[3, 0x78, 1] }));
    assert_eq!(found[2], Err(Error::BadLength));
}

#[test]
fn hub_descriptors() {
    let hub = HubDescriptor::parse(&bytes(QEMU_HUB)).unwrap();
    assert_eq!((hub.ports, hub.power_switching), (8, PowerSwitching::None));
    assert_eq!((hub.power_good_ms, hub.current_ma, hub.think_time), (2, 0, 8));
    assert!(!hub.is_compound && (1..=8).all(|port| hub.is_removable(port)));

    let hub = HubDescriptor::parse(&bytes("09 29 04 e5 00 32 64 14 ff")).unwrap();
    assert_eq!((hub.ports, hub.power_switching), (4, PowerSwitching::EachPort));
    assert_eq!((hub.power_good_ms, hub.current_ma, hub.think_time), (100, 100, 32));
    assert!(hub.is_compound);
    let fixed: Vec<_> = (1..=4).filter(|&port| !hub.is_removable(port)).collect();
    assert_eq!(fixed, [2, 4]);

    let mut most = vec![0xff; 71];
    most[..3].copy_from_slice(&[71, 0x29, 255]);
    let hub = HubDescriptor::parse(&most).unwrap();
    assert!((1..=255).all(|port| !hub.is_removable(port)));
    most[0] = 38;
    assert_eq!(HubDescriptor::parse(&most), Err(Error::BadLength));

    let error = |hex: &str| HubDescriptor::parse(&bytes(hex)).err();
    assert_eq!(error("08 29 08 00 00 00 00 00"), Some(Error::BadLength), "port 8 is in byte 2");
    assert_eq!(error("08 29 07 00 00 00 00 00"), None);
    assert_eq!(error("09 29 00 00 00 00 00 00 ff"), Some(Error::BadValue));
    assert_eq!(error("09 2a 04 00 00 00 00 00 ff"), Some(Error::WrongKind));
    assert_eq!(error("09 29 04 00 00 00 00 00"), Some(Error::Truncated));
}

#[test]
fn hub_and_port_status() {
    let status = HubStatus::parse(&bytes("02 00 01 00")).unwrap();
    let expected = HubStatus {
        is_local_power_lost: false,
        is_over_current: true,
        local_power_changed: true,
        over_current_changed: false,
    };
    assert_eq!(status, expected);

    let port = |hex: &str| PortStatus::parse(&bytes(hex)).unwrap();
    let plugged = port("01 01 01 00");
    assert!(plugged.is_connected() && plugged.is_powered() && !plugged.is_enabled());
    assert_eq!(plugged.speed(), None);
    assert_eq!(plugged.changes().collect::<Vec<_>>(), [PortFeature::ConnectionChange]);
    assert!(port("01 00 00 00").is_powered(), "a connected port has power");
    assert!(port("00 01 00 00").is_powered() && !port("00 00 00 00").is_powered());
    let ready = port("03 03 10 00");
    assert_eq!(ready.speed(), Some(Speed::Low));
    assert_eq!(ready.changes().collect::<Vec<_>>(), [PortFeature::ResetChange]);
    assert_eq!(port("03 01 00 00").speed(), Some(Speed::Full));
    assert_eq!(port("03 05 00 00").speed(), Some(Speed::High));
    let states = |hex| {
        let port = port(hex);
        [port.is_suspended(), port.is_over_current(), port.is_in_reset()]
    };
    assert_eq!(states("04 00 00 00"), [true, false, false]);
    assert_eq!(states("08 00 00 00"), [false, true, false]);
    assert_eq!(states("10 00 00 00"), [false, false, true]);
    assert_eq!(port("00 00 ff ff").changes().count(), 5);
    let all: Vec<_> = port("00 00 1f 00").changes().map(|feature| feature as u16).collect();
    assert_eq!(all, [16, 17, 18, 19, 20]);
    assert_eq!(PortStatus::parse(&[1, 0, 1]), Err(Error::Truncated));
}

#[test]
fn status_changes() {
    let found = |bytes: &[u8], ports| changes(bytes, ports).collect::<Vec<_>>();
    assert_eq!(found(&[0x04, 0x00], 8), [2]);
    assert_eq!(found(&[0x01, 0x01], 8), [0, 8]);
    assert_eq!(found(&[0xff, 0xff], 4), [0, 1, 2, 3, 4], "a port that isn't there");
    assert_eq!(found(&[0x02], 200), [1]);
    assert_eq!(found(&[], 4), []);
    assert_eq!(found(&[0xff; 40], 255).len(), 256);
}

#[test]
fn requests() {
    let cases = [
        (Setup::device_descriptor(8), "80 06 00 01 00 00 08 00"),
        (Setup::configuration_descriptor(1, 0x1234), "80 06 01 02 00 00 34 12"),
        (Setup::string_descriptor(2, 0x409, 255), "80 06 02 03 09 04 ff 00"),
        (Setup::set_configuration(1), "00 09 01 00 00 00 00 00"),
        (Setup::set_interface(2, 1), "01 0b 01 00 02 00 00 00"),
        (Setup::clear_halt(0x81), "02 01 00 00 81 00 00 00"),
        (Setup::report_descriptor(1, 0x3f), "81 06 00 22 01 00 3f 00"),
        (Setup::set_report(0, ReportKind::Output, 0, 1), "21 09 00 02 00 00 01 00"),
        (Setup::set_idle(1, 125, 2), "21 0a 02 7d 01 00 00 00"),
        (Setup::set_protocol(1, Protocol::Report), "21 0b 01 00 01 00 00 00"),
        (Setup::set_protocol(0, Protocol::Boot), "21 0b 00 00 00 00 00 00"),
        (Setup::hub_descriptor(71), "a0 06 00 29 00 00 47 00"),
        (Setup::hub_status(), "a0 00 00 00 00 00 04 00"),
        (Setup::clear_hub_feature(HubFeature::OverCurrentChange), "20 01 01 00 00 00 00 00"),
        (Setup::port_status(3), "a3 00 00 00 03 00 04 00"),
        (Setup::set_port_feature(3, PortFeature::Power), "23 03 08 00 03 00 00 00"),
        (Setup::set_port_feature(1, PortFeature::Reset), "23 03 04 00 01 00 00 00"),
        (Setup::clear_port_feature(2, PortFeature::ConnectionChange), "23 01 10 00 02 00 00 00"),
        (Setup::clear_port_feature(2, PortFeature::Enable), "23 01 01 00 02 00 00 00"),
        (Setup::clear_translator(5, 3), "23 08 50 00 03 00 00 00"),
        (Setup::clear_translator(127, 1), "23 08 f0 07 01 00 00 00"),
    ];
    for (setup, expected) in cases {
        assert_eq!(setup.to_bytes()[..], bytes(expected), "{setup:?}");
        assert_eq!(setup.is_to_host(), setup.request_type >= 0x80);
    }
}
