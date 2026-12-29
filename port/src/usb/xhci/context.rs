//! The contexts (6.2): what the driver says of a device and its endpoints in an *input
//! context*, which the controller copies into the device's own.
//!
//! A context takes 32 bytes, or 64 of which the second half is reserved.  An input context
//! is a control context, which says what is added and dropped, the slot context, and one for
//! each endpoint by its index: 1 is endpoint 0, and any other is twice its number, plus 1
//! if it sends to the host.

use super::ring::TRB_LEN;
use crate::dma::Shared;
use usb::Speed;

/// The contexts of a device, that of the slot among them.
pub(super) const CONTEXTS: usize = 32;

/// The most bytes that an input context takes.
pub(super) const INPUT_LEN: usize = (CONTEXTS + 1) * 64;

/// The index of endpoint 0.
pub(super) const CONTROL: u8 = 1;

/// Where the words of a control context are that drop and that add.
const DROPS: usize = 0;
const ADDS: usize = 4;

/// Slot context: the speed, and the last context that is used, in word 0.  The port is in
/// word 1.
const SPEED_SHIFT: u32 = 20;
const LAST_SHIFT: u32 = 27;
const PORT_SHIFT: u32 = 16;

/// Endpoint context: the interval in word 0, and in word 1 how often a transfer is tried
/// again, the type and the size of a packet.
const INTERVAL_SHIFT: u32 = 16;
const RETRIES: u32 = 3 << 1;
const TYPE_SHIFT: u32 = 3;
const PACKET_SHIFT: u32 = 16;
const TYPE_CONTROL: u32 = 4;
const TYPE_INTERRUPT_OUT: u32 = 3;
const TYPE_INTERRUPT_IN: u32 = 7;

/// The average length of a control endpoint's TRBs, in word 4 (4.14.1.1), whose upper half
/// is the most bytes in an interval.
const CONTROL_AVERAGE: u32 = 8;
const PER_INTERVAL_SHIFT: u32 = 16;

/// Where a device is.
///
/// It is at a root port.  One behind a hub also has a route from that port, and at low or
/// full speed behind a fast hub the slot and port of the hub that translates for it.  They
/// go into words 0 and 2 of the slot context, which are 0 without them.
#[derive(Clone, Copy)]
pub(super) struct Place {
    pub port: u8,
    pub speed: Speed,
}

/// The kinds of endpoint that there are transfers for.  Isochronous ones would have the
/// types 1 and 5, no retries and the same interval at high speed.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Kind {
    Control,

    /// An interrupt endpoint, which `sends` to the host or takes, with its interval as the
    /// descriptor has it.
    Interrupt {
        sends: bool,
        interval: u8,
    },
}

/// An endpoint as the controller has to know it.
#[derive(Clone, Copy)]
pub(super) struct Endpoint {
    pub kind: Kind,
    pub max_packet: u16,

    /// Where its ring goes on, with the cycle state.
    pub ring: u64,
}

/// The ID that PORTSC and a slot context have for a speed (7.2.2.1.1).
pub(super) fn speed_id(speed: Speed) -> u8 {
    match speed {
        Speed::Full => 1,
        Speed::Low => 2,
        Speed::High => 3,
    }
}

/// The interval of a context, a power of two of 125 us, for the `interval` of an interrupt
/// endpoint's descriptor (6.2.3.6).
///
/// At high speed the descriptor has the power plus 1, and otherwise a number of ms, which is
/// rounded down.  So it is from 3 to 10 there, as it has to be, and an endpoint is never asked
/// less often than it wants.  0, which no descriptor may have, is taken as 1.
fn interval_power(speed: Speed, interval: u8) -> u32 {
    let interval = u32::from(interval).max(1);
    match speed {
        Speed::High => interval.min(16) - 1,
        Speed::Low | Speed::Full => (interval * 8).ilog2(),
    }
}

/// The input context of the next command, which is in `memory` at `start`, with contexts of
/// `size` bytes.
pub(super) struct Input<'a> {
    memory: &'a Shared,
    start: usize,
    size: usize,
}

impl<'a> Input<'a> {
    /// One that adds and drops nothing.  No command may be using the memory.
    pub fn new(memory: &'a Shared, start: usize, size: usize) -> Self {
        memory.clear_part(start, INPUT_LEN);
        Self { memory, start, size }
    }

    /// The offset of the context at `index` of a device.
    fn at(&self, index: u8) -> usize {
        self.start + (usize::from(index) + 1) * self.size
    }

    fn set(&self, word: usize, bits: u32) {
        let old: u32 = self.memory.read(self.start + word);
        self.memory.write(self.start + word, old | bits);
    }

    /// Say where the device is, and that `last` is the last context it uses.
    pub fn add_slot(&self, place: Place, last: u8) {
        let at = self.at(0);
        let speed = u32::from(speed_id(place.speed));
        self.memory.write(at, speed << SPEED_SHIFT | u32::from(last) << LAST_SHIFT);
        self.memory.write(at + 4, u32::from(place.port) << PORT_SHIFT);
        self.set(ADDS, 1);
    }

    pub fn drop_endpoint(&self, index: u8) {
        self.set(DROPS, 1 << index);
    }

    pub fn add_endpoint(&self, index: u8, speed: Speed, endpoint: Endpoint) {
        let at = self.at(index);
        let packet = u32::from(endpoint.max_packet);
        let (interval, kind, lengths) = match endpoint.kind {
            Kind::Control => (0, TYPE_CONTROL, CONTROL_AVERAGE),
            Kind::Interrupt { sends, interval } => {
                let kind = if sends { TYPE_INTERRUPT_IN } else { TYPE_INTERRUPT_OUT };
                (interval_power(speed, interval), kind, packet << PER_INTERVAL_SHIFT | packet)
            }
        };
        self.memory.write(at, interval << INTERVAL_SHIFT);
        self.memory.write(at + 4, RETRIES | kind << TYPE_SHIFT | packet << PACKET_SHIFT);
        self.memory.write(at + 8, endpoint.ring);
        self.memory.write(at + TRB_LEN, lengths);
        self.set(ADDS, 1 << index);
    }

    pub fn address(&self) -> u64 {
        self.memory.address(self.start)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The table of 6.2.3.6, at its edges.
    #[test]
    fn intervals() {
        let slow = [(0, 3), (1, 3), (2, 4), (3, 4), (4, 5), (8, 6), (10, 6), (127, 9), (255, 10)];
        for (interval, power) in slow {
            assert_eq!(interval_power(Speed::Full, interval), power, "{interval}");
            assert_eq!(interval_power(Speed::Low, interval), power, "{interval}");
        }
        for (interval, power) in [(0, 0), (1, 0), (4, 3), (16, 15), (17, 15), (255, 15)] {
            assert_eq!(interval_power(Speed::High, interval), power, "{interval}");
        }
    }
}
