//! The contexts (6.2): what the driver says of a device and its endpoints in an *input
//! context*, which the controller copies into the device's own.
//!
//! A context takes 32 bytes, or 64 of which the second half is reserved.  An input context
//! is a control context, which says what is added and dropped, the slot context, and one for
//! each endpoint by its index: 1 is endpoint 0, and any other is twice its number, plus 1
//! if it sends to the host.

use super::ring::TRB_LEN;
use crate::dma::Shared;
use crate::usb::HubInfo;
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

/// Slot context: the route, the speed, whether there are many translators, whether it is a hub
/// and the last context that is used, in word 0.  The root port and a hub's number of ports are
/// in word 1, and in word 2 the slot and port of the hub that translates, and a hub's think time.
const SPEED_SHIFT: u32 = 20;
const MANY_TRANSLATORS: u32 = 1 << 25;
const IS_HUB: u32 = 1 << 26;
const LAST_SHIFT: u32 = 27;
const PORT_SHIFT: u32 = 16;
const PORTS_SHIFT: u32 = 24;
const TRANSLATOR_PORT_SHIFT: u32 = 8;
const THINK_TIME_SHIFT: u32 = 16;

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

/// The most hubs that can be between a device and its root port (USB 2.0, 4.1.1).
pub(super) const HUBS_MAX: u32 = 5;

/// The bits of a route for each hub, and the highest port that they can say.
const ROUTE_BITS: u32 = 4;
const ROUTE_PORT_MAX: u8 = 15;

/// The hub that translates for a slow device: the last fast one on the way to it.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Translator {
    /// The hub's number and slot.
    pub hub: u32,
    pub slot: u8,

    /// Its port that leads to the device.
    pub port: u8,

    /// Whether each of its ports has a translator.
    pub is_one_of_many: bool,
}

/// Where a device is.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Place {
    /// The root port that leads to it.
    pub port: u8,

    /// The ports of the hubs that do from there, the first in the lowest bits.
    pub route: u32,
    pub speed: Speed,
    pub translator: Option<Translator>,
}

impl Place {
    /// The place of a device at the root port `port`.
    pub const fn at_root(port: u8, speed: Speed) -> Self {
        Self { port, route: 0, speed, translator: None }
    }

    /// The place of a device at `port` of the hub `number` which is here and has `slot`.
    pub fn behind(&self, number: u32, slot: u8, hub: HubInfo, port: u8, speed: Speed) -> Self {
        let translator = match (speed, self.speed) {
            (Speed::High, _) => None,
            (_, Speed::High) => {
                let is_one_of_many = hub.has_many_translators;
                Some(Translator { hub: number, slot, port, is_one_of_many })
            }
            _ => self.translator,
        };
        let step = u32::from(port.min(ROUTE_PORT_MAX)) << (ROUTE_BITS * self.hubs());
        Self { port: self.port, route: self.route | step, speed, translator }
    }

    /// The number of hubs between the device and its root port.
    pub fn hubs(&self) -> u32 {
        (u32::BITS - self.route.leading_zeros()).div_ceil(ROUTE_BITS)
    }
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

    /// Say where the device is, whether it is a `hub`, and that `last` is the last context it
    /// uses.  Only a fast hub translates.
    pub fn add_slot(&self, place: Place, hub: Option<HubInfo>, last: u8) {
        let at = self.at(0);
        let speed = u32::from(speed_id(place.speed));
        let mut words = [
            place.route | speed << SPEED_SHIFT | u32::from(last) << LAST_SHIFT,
            u32::from(place.port) << PORT_SHIFT,
            0,
        ];
        let mut has_many = false;
        if let Some(translator) = place.translator {
            has_many = translator.is_one_of_many;
            words[2] =
                u32::from(translator.slot) | u32::from(translator.port) << TRANSLATOR_PORT_SHIFT;
        }
        if let Some(hub) = hub {
            words[0] |= IS_HUB;
            words[1] |= u32::from(hub.ports) << PORTS_SHIFT;
            if place.speed == Speed::High {
                has_many = hub.has_many_translators;
                words[2] = (u32::from(hub.think_time) / 8).saturating_sub(1) << THINK_TIME_SHIFT;
            }
        }
        if has_many {
            words[0] |= MANY_TRANSLATORS;
        }
        self.memory.write(at, words[0]);
        self.memory.write(at + 4, words[1]);
        self.memory.write(at + 8, words[2]);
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

    /// Hubs behind one another, of which the second is the last fast one.
    #[test]
    fn places() {
        let hub = |has_many_translators| HubInfo { ports: 20, think_time: 8, has_many_translators };
        let first = Place::at_root(2, Speed::High);
        let second = first.behind(7, 1, hub(true), 3, Speed::High);
        let third = second.behind(8, 2, hub(false), 20, Speed::Full);
        let fourth = third.behind(9, 3, hub(true), 1, Speed::Full);
        let mouse = fourth.behind(10, 4, hub(true), 4, Speed::Low);
        let places = [first, second, third, fourth, mouse];
        assert_eq!(places.map(|place| place.route), [0, 0x3, 0xf3, 0x1f3, 0x41f3]);
        assert_eq!(places.map(|place| place.hubs()), [0, 1, 2, 3, 4]);
        assert!(places.iter().all(|place| place.port == 2));
        let translator = Some(Translator { hub: 8, slot: 2, port: 20, is_one_of_many: false });
        assert!(first.translator.is_none() && second.translator.is_none());
        assert!(places[2..].iter().all(|place| place.translator == translator));
        let slow = Place::at_root(1, Speed::Full).behind(7, 1, hub(true), 1, Speed::Low);
        assert!(slow.translator.is_none());
    }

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
