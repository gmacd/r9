//! xHCI host controllers: here the registers and what they mean, in [`driver`] the
//! driver of a controller, in [`device`] what it does with devices, in [`hub`] the ports
//! as those of a hub, and in [`ring`] and [`context`] what is in the memory that it shares
//! with the controller.
//!
//! The sections named here are those of Intel's eXtensible Host Controller
//! Interface specification, revision 1.2.  `spike/reference/xhci.md` has what is needed
//! of it.  The capability registers start at offset 0, and the operational ones after
//! them, at [`Capabilities::operational`].  What they hold comes from the device and
//! isn't trusted.

pub mod context;
pub mod device;
pub mod driver;
pub mod hub;
pub mod ring;
#[cfg(test)]
mod tests;

use core::iter::from_fn;
use core::ops::RangeInclusive;

use crate::Result;

/// The capability registers (5.3).  The first has the length of them all in bits
/// 7:0 and the interface's version in 31:16.
pub const CAPLENGTH: usize = 0x00;
pub const HCSPARAMS1: usize = 0x04;
pub const HCSPARAMS2: usize = 0x08;
pub const HCCPARAMS1: usize = 0x10;

/// Where the doorbells and the runtime registers are, in bits 31:2 and 31:5.
const DBOFF: usize = 0x14;
pub const RTSOFF: usize = 0x18;
const DBOFF_RESERVED: u32 = 0b11;
pub const RTSOFF_RESERVED: u32 = 0b1_1111;

/// The least length of the capability registers.
const MIN_CAPLENGTH: usize = 0x20;

/// The operational registers (5.4), from [`Capabilities::operational`].
pub const USBCMD: usize = 0x00;
pub const USBSTS: usize = 0x04;
pub const PAGESIZE: usize = 0x08;
pub const CONFIG: usize = 0x38;
pub const CRCR: usize = 0x18;
pub const DCBAAP: usize = 0x30;

/// USBCMD: runs the controller, and resets it, which clears the bit when it is
/// done (5.4.1).
pub const USBCMD_RUN: u32 = 1 << 0;
pub const USBCMD_RESET: u32 = 1 << 1;

/// USBCMD: lets the interrupters interrupt.
const USBCMD_INTERRUPTER: u32 = 1 << 2;

/// USBCMD: lets the controller interrupt, and signal an error of the system.
pub const USBCMD_INTERRUPTS: u32 = 0b11 << 2;

/// USBSTS: the controller is halted, and it isn't ready to be written to (5.4.2).
pub const USBSTS_HALTED: u32 = 1 << 0;
pub const USBSTS_NOT_READY: u32 = 1 << 11;

/// USBSTS: an access to memory failed, an interrupter has interrupted, which a 1
/// clears, and the controller failed inside.
const USBSTS_MEMORY_ERROR: u32 = 1 << 2;
const USBSTS_INTERRUPT: u32 = 1 << 3;
const USBSTS_CONTROLLER_ERROR: u32 = 1 << 12;

/// CRCR (5.4.5): aborts the command in progress, and says that the ring runs.
const CRCR_ABORT: u32 = 1 << 2;
const CRCR_RUNNING: u32 = 1 << 3;

/// The runtime registers of the first interrupter (5.5.2), from the runtime registers'
/// start, and the end of them.
const IMAN: usize = 0x20;
const IMOD: usize = 0x24;
pub const ERSTSZ: usize = 0x28;
pub const ERSTBA: usize = 0x30;
pub const ERDP: usize = 0x38;
const RUNTIME_LEN: usize = 0x40;

/// IMAN: an interrupt is pending, which a 1 clears, and interrupts are enabled.
const IMAN_PENDING: u32 = 1 << 0;
const IMAN_ENABLE: u32 = 1 << 1;

/// ERSTSZ: the entries of the segment table.
pub const ERSTSZ_SIZE: u32 = 0xffff;

/// ERDP: no interrupt comes while this is set, and a 1 clears it.
const ERDP_BUSY: u32 = 1 << 3;

/// What registers give that nothing answers for.
const NO_ANSWER: u32 = !0;

/// CONFIG: how many device slots are enabled (5.4.7).
pub const CONFIG_SLOTS: u32 = 0xff;

/// PORTSC (5.4.8): a device is connected, the port is enabled, too much current is
/// drawn, and the port has power.
pub const PORTSC_CONNECTED: u32 = 1 << 0;
pub const PORTSC_ENABLED: u32 = 1 << 1;
pub const PORTSC_OVERCURRENT: u32 = 1 << 3;
pub const PORTSC_POWER: u32 = 1 << 9;

/// PORTSC: the port is being reset, which a 1 starts.
const PORTSC_RESET: u32 = 1 << 4;

/// PORTSC: the state of the link, and that of a suspended one.
const PORTSC_LINK: u32 = 0xf << 5;
const PORTSC_LINK_SUSPENDED: u32 = 3 << 5;

/// PORTSC: what has changed, each cleared by a 1: the connection, the port having been
/// disabled by an error, the overcurrent, and a reset having ended.
const PORTSC_CONNECTION_CHANGE: u32 = 1 << 17;
const PORTSC_ENABLE_CHANGE: u32 = 1 << 18;
const PORTSC_OVERCURRENT_CHANGE: u32 = 1 << 20;
const PORTSC_RESET_CHANGE: u32 = 1 << 21;

/// PORTSC: all changes, with those of a warm reset, the link and the port's configuration.
const PORTSC_CHANGES: u32 = 0x7f << 17;

/// The bits of PORTSC that a write has to repeat to keep: the power, the
/// indicators, and what wakes the system.  Among the others are those that a 1
/// clears, of which Port Enabled is one, and those by which a 1 starts a reset.
const PORTSC_KEPT: u32 = PORTSC_POWER | 0b11 << 14 | 0b111 << 25;

/// The extended capabilities' ID of a Supported Protocol, its length, and the name
/// that USB has there, "USB " (7.2).
const SUPPORTED_PROTOCOL: u32 = 2;
const SUPPORTED_PROTOCOL_LEN: usize = 0x10;
const NAME_USB: u32 = 0x2042_5355;

/// No controller has a use for more extended capabilities than this.
const MAX_EXTENDED_CAPABILITIES: usize = 64;

/// The register of port `port`, counted from 1, among the operational ones.
pub const fn portsc(port: u8) -> usize {
    0x400 + 0x10 * (port as usize - 1)
}

/// What to write to a PORTSC that reads `portsc` to switch the port's power, and
/// change nothing else.
pub const fn portsc_with_power(portsc: u32, on: bool) -> u32 {
    portsc & PORTSC_KEPT & !PORTSC_POWER | if on { PORTSC_POWER } else { 0 }
}

/// What to write to a PORTSC that reads `portsc` to write a 1 to the bits `bits` too, and
/// change nothing else.
const fn portsc_with(portsc: u32, bits: u32) -> u32 {
    portsc & PORTSC_KEPT | bits
}

/// The speed that a PORTSC shows, by the ID that it has for its protocol.  On a
/// USB 2 port it is valid only after the port has been reset.
pub const fn port_speed_id(portsc: u32) -> u8 {
    (portsc >> 10 & 0xf) as u8
}

/// The name of a speed ID, where the protocol defines none of its own (7.2.2.1.1).
pub const fn default_speed_name(id: u8) -> &'static str {
    match id {
        0 => "undefined",
        1 => "full",
        2 => "low",
        3 => "high",
        4 => "super",
        5..=7 => "super plus",
        _ => "unknown",
    }
}

/// The page size that PAGESIZE gives in its lowest bit set.
pub const fn page_size(pagesize: u32) -> Option<usize> {
    match pagesize & 0xffff {
        0 => None,
        bits => Some(0x1000 << bits.trailing_zeros()),
    }
}

/// What the capability registers say.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capabilities {
    /// Where the operational registers start.
    pub operational: usize,

    /// The interface's version in BCD: 0x0120 is 1.2.
    pub version: u16,
    pub slots: u8,
    pub interrupters: u16,

    /// The highest port number.
    pub ports: u8,

    /// The pages of memory that the controller wants for itself.
    pub scratchpads: u16,

    /// The bytes that a context takes.
    pub context_size: usize,

    /// The controller uses all 64 bits of an address, and not only the lower half.
    pub has_wide_addresses: bool,

    /// The ports' power can be switched.
    pub power_switches: bool,

    /// Where the first extended capability is, or 0 if there is none.
    extended: usize,
}

impl Capabilities {
    /// Read the registers with `read`, which takes an offset.
    pub fn read(read: impl Fn(usize) -> u32) -> Result<Self> {
        let [first, params1, params2, cparams1] =
            [CAPLENGTH, HCSPARAMS1, HCSPARAMS2, HCCPARAMS1].map(read);
        let operational = (first & 0xff) as usize;
        if operational < MIN_CAPLENGTH || !operational.is_multiple_of(4) {
            return Err("the xhci registers have no valid length");
        }
        let ports = (params1 >> 24) as u8;
        if ports == 0 {
            return Err("the xhci controller has no ports");
        }
        Ok(Self {
            operational,
            version: (first >> 16) as u16,
            slots: params1 as u8,
            interrupters: (params1 >> 8 & 0x7ff) as u16,
            ports,
            scratchpads: ((params2 >> 21 & 0x1f) << 5 | params2 >> 27) as u16,
            context_size: if cparams1 & 1 << 2 == 0 { 32 } else { 64 },
            has_wide_addresses: cparams1 & 1 << 0 != 0,
            power_switches: cparams1 & 1 << 3 != 0,
            extended: (cparams1 >> 16) as usize * 4,
        })
    }

    /// The protocols that the controller names for its ports, from registers of
    /// `len` bytes that `read` reads.
    pub fn protocols(
        &self,
        len: usize,
        read: impl Fn(usize) -> u32,
    ) -> impl Iterator<Item = Protocol> {
        let ports = self.ports;
        extended_capabilities(self.extended, len, read)
            .filter_map(move |capability| Protocol::decode(capability, ports))
    }
}

/// The first words of each extended capability in a list that starts at `first`
/// (7).  Each says how much further on the next one is.  One that doesn't fit in
/// the `len` bytes of registers ends the list, and so does an unlikely number.
fn extended_capabilities(
    first: usize,
    len: usize,
    read: impl Fn(usize) -> u32,
) -> impl Iterator<Item = [u32; 3]> {
    let mut next = Some(first).filter(|first| *first != 0);
    from_fn(move || {
        let reg = next.filter(|reg| *reg <= len.saturating_sub(SUPPORTED_PROTOCOL_LEN))?;
        let header = read(reg);
        let further = (header >> 8 & 0xff) as usize * 4;
        next = (further != 0).then_some(reg + further);
        let is_protocol = header & 0xff == SUPPORTED_PROTOCOL;
        Some(if is_protocol { [header, read(reg + 4), read(reg + 8)] } else { [header, 0, 0] })
    })
    .take(MAX_EXTENDED_CAPABILITIES)
}

/// A version of USB, and the root ports that speak it (7.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Protocol {
    pub major: u8,

    /// The minor version in BCD: 0x10 is .1.
    pub minor: u8,
    first: u8,
    last: u8,

    /// The protocol gives its speed IDs meanings of its own.
    pub own_speeds: bool,
}

impl Protocol {
    /// The protocol in the first words of an extended capability, or `None` if they
    /// are another's, or name ports that a controller with `ports` ports lacks.
    fn decode([header, name, ports_word]: [u32; 3], ports: u8) -> Option<Self> {
        if header & 0xff != SUPPORTED_PROTOCOL || name != NAME_USB {
            return None;
        }
        let [first, count, ..] = ports_word.to_le_bytes();
        let last = first.checked_add(count.checked_sub(1)?)?;
        (first != 0 && last <= ports).then_some(Self {
            major: (header >> 24) as u8,
            minor: (header >> 16) as u8,
            first,
            last,
            own_speeds: ports_word >> 28 != 0,
        })
    }

    pub fn ports(&self) -> RangeInclusive<u8> {
        self.first..=self.last
    }
}

#[cfg(test)]
mod register_tests {
    use super::*;
    use std::cell::Cell;

    /// Registers that hold `words` at their offsets, and 0 elsewhere.
    fn registers(words: &[(usize, u32)]) -> impl Fn(usize) -> u32 + Copy {
        |reg| words.iter().find(|(at, _)| *at == reg).map_or(0, |(_, word)| *word)
    }

    const PARAMETERS: [(usize, u32); 4] =
        [(0x00, 0x0120_0020), (0x04, 0x0300_0440), (0x08, 0x1840_00f1), (0x10, 0x0220_fe6d)];

    fn protocols(words: &[(usize, u32)], len: usize) -> Vec<Protocol> {
        let mut all = PARAMETERS.to_vec();
        all.extend(words);
        let read = registers(&all);
        Capabilities::read(read).unwrap().protocols(len, read).collect()
    }

    const USB2: Protocol = Protocol { major: 2, minor: 0, first: 1, last: 2, own_speeds: false };

    #[test]
    fn the_parameters_are_decoded() {
        let expected = Capabilities {
            operational: 0x20,
            version: 0x0120,
            slots: 64,
            interrupters: 4,
            ports: 3,
            scratchpads: 2 << 5 | 3,
            context_size: 64,
            has_wide_addresses: true,
            power_switches: true,
            extended: 0x880,
        };
        assert_eq!(Capabilities::read(registers(&PARAMETERS)), Ok(expected));
    }

    #[test]
    fn registers_that_are_not_a_controllers_are_refused() {
        for word in [0, !0] {
            assert!(Capabilities::read(|_| word).is_err(), "{word:#x}");
        }
        for (reg, word) in [(0x00, 0x0120_001c), (0x00, 0x0120_0021), (0x04, 0x0000_0440)] {
            let read = |at| if at == reg { word } else { registers(&PARAMETERS)(at) };
            assert!(Capabilities::read(read).is_err(), "{reg:#x} {word:#x}");
        }
    }

    #[test]
    fn page_sizes() {
        assert_eq!(
            [0, 1, 0b10, 0x8000, 0x1_0000].map(page_size),
            [None, Some(0x1000), Some(0x2000), Some(128 << 20), None]
        );
    }

    /// The offsets in the table of 5.4.8.
    #[test]
    fn port_registers() {
        assert_eq!([1, 2, 255].map(portsc), [0x400, 0x410, 0x13e0]);
    }

    /// Whatever a port shows, switching its power writes no 1 to a bit that a 1
    /// clears (1, 17 to 23) or that starts something (4, 16, 31).
    #[test]
    fn a_change_of_power_writes_nothing_else() {
        for on in [false, true] {
            let power = u32::from(on) << 9;
            assert_eq!(portsc_with_power(!0, on), 0x0e00_c000 | power);
            assert_eq!(portsc_with_power(0, on), power);
            for bit in [0, 1, 2, 3, 4, 5, 8, 10, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 30, 31] {
                assert_eq!(portsc_with_power(1 << bit, on), power, "bit {bit}");
            }
        }
    }

    #[test]
    fn speeds() {
        let of = |id: u32| default_speed_name(port_speed_id(id << 10 | 0xffff_c3ff));
        assert_eq!([0, 1, 2, 3, 4].map(of), ["undefined", "full", "low", "high", "super"]);
        assert_eq!(of(15), "unknown");
    }

    /// Another kind of capability comes first and between the two protocols.
    #[test]
    fn protocols_are_found_in_the_list() {
        let words = [
            (0x880, 0x0000_0401),
            (0x890, 0x0200_0802),
            (0x894, 0x2042_5355),
            (0x898, 0x0018_0201),
            (0x8b0, 0x0000_0c0a),
            (0x8e0, 0x0310_0002),
            (0x8e4, 0x2042_5355),
            (0x8e8, 0x1000_0103),
        ];
        let usb3 = Protocol { major: 3, minor: 0x10, first: 3, last: 3, own_speeds: true };
        assert_eq!(protocols(&words, 0x1_0000), [USB2, usb3]);
        assert_eq!(protocols(&words, 0x8f0), [USB2, usb3]);
        assert_eq!(protocols(&words, 0x8ec), [USB2]);
        assert_eq!(protocols(&words, 0), []);
        assert_eq!(protocols(&[], 0x1_0000), []);
        assert_eq!(USB2.ports(), 1..=2);
    }

    #[test]
    fn a_protocol_without_a_name_or_with_ports_that_are_not_there_is_left_out() {
        let decode = |name, ports| Protocol::decode([0x0200_0002, name, ports], 3);
        assert_eq!(decode(NAME_USB, 0x0201), Some(USB2));
        assert_eq!(decode(NAME_USB + 1, 0x0201), None);
        for ports in [0x0000, 0x0001, 0x0200, 0x0203, 0x0302, 0x01ff, 0xffff, 0x0104] {
            assert_eq!(decode(NAME_USB, ports), None, "{ports:#x}");
        }
        assert_eq!(Protocol::decode([0x0200_0001, NAME_USB, 0x0201], 3), None);
    }

    /// Pointers only lead forward, so what comes closest to a loop is a register
    /// that reads the same everywhere.
    #[test]
    fn a_list_without_an_end_is_given_up() {
        for word in [0x0102, 0x0000_0101, !0] {
            let reads = Cell::new(0);
            let count = extended_capabilities(0x880, 0x10_0000, |_| {
                reads.set(reads.get() + 1);
                word
            })
            .count();
            assert!(count <= 64 && reads.get() <= 3 * 64, "{word:#x}: {count}");
        }
    }

    #[test]
    fn a_pointer_out_of_range_ends_the_list() {
        for first in [0x1000 - 0xc, 0x1000, 0x3_fffc] {
            let read = |reg| panic!("a read at {reg:#x}");
            assert_eq!(extended_capabilities(first, 0x1000, read).count(), 0);
        }
        let read = |reg| if reg == 0xf00 { 0xff01 } else { panic!("a read at {reg:#x}") };
        assert_eq!(extended_capabilities(0xf00, 0x1000, read).count(), 1);
    }
}
