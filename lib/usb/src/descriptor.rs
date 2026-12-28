//! The standard descriptors and HID's.

use crate::hub::Speed;
use crate::{Error, Result, word};

/// The values of a descriptor's type.
pub mod kind {
    pub const DEVICE: u8 = 1;
    pub const CONFIGURATION: u8 = 2;
    pub const STRING: u8 = 3;
    pub const INTERFACE: u8 = 4;
    pub const ENDPOINT: u8 = 5;
    pub const INTERFACE_ASSOCIATION: u8 = 11;
    pub const HID: u8 = 0x21;
    pub const REPORT: u8 = 0x22;
    pub const HUB: u8 = 0x29;
}

/// The class of an interface with HID's reports.
pub const CLASS_HID: u8 = 3;

/// The class of a hub.
pub const CLASS_HUB: u8 = 9;

const HID_SUBCLASS_BOOT: u8 = 1;
const HID_PROTOCOL_KEYBOARD: u8 = 1;
const HID_PROTOCOL_MOUSE: u8 = 2;

const HEADER_LEN: usize = 2;
const DEVICE_LEN: usize = 18;
const CONFIGURATION_LEN: usize = 9;
const INTERFACE_LEN: usize = 9;
const ENDPOINT_LEN: usize = 7;

/// Where the list of class descriptors begins in HID's, and the length of an entry.
const HID_LIST: usize = 6;
const HID_ENTRY_LEN: usize = 3;

/// One descriptor, of any kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Descriptor<'a> {
    /// Its type, one of [`kind`]'s or another.
    pub kind: u8,
    /// All of it, with its length and type.
    pub bytes: &'a [u8],
}

impl<'a> Descriptor<'a> {
    /// The descriptor at the start of `bytes`.
    pub fn first(bytes: &'a [u8]) -> Result<Self> {
        let &[len, kind, ..] = bytes else { return Err(Error::Truncated) };
        if usize::from(len) < HEADER_LEN {
            return Err(Error::BadLength);
        }
        let bytes = bytes.get(..usize::from(len)).ok_or(Error::Truncated)?;
        Ok(Self { kind, bytes })
    }

    /// The descriptor at the start of `bytes`, which must be of `kind` and at least `len`
    /// bytes long.
    pub(crate) fn expect(bytes: &'a [u8], kind: u8, len: usize) -> Result<Self> {
        let descriptor = Self::first(bytes)?;
        if descriptor.kind != kind {
            return Err(Error::WrongKind);
        }
        descriptor.at_least(len)
    }

    fn at_least(self, len: usize) -> Result<Self> {
        if self.bytes.len() < len { Err(Error::BadLength) } else { Ok(self) }
    }
}

/// The descriptors in some bytes, one after another.  An error is the last thing it gives.
#[derive(Clone, Debug)]
pub struct Descriptors<'a> {
    rest: &'a [u8],
}

impl<'a> Descriptors<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { rest: bytes }
    }
}

impl<'a> Iterator for Descriptors<'a> {
    type Item = Result<Descriptor<'a>>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.rest.is_empty() {
            return None;
        }
        let descriptor = Descriptor::first(self.rest);
        self.rest = match &descriptor {
            Ok(descriptor) => self.rest.get(descriptor.bytes.len()..).unwrap_or_default(),
            Err(_) => &[],
        };
        Some(descriptor)
    }
}

/// What a device is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Device {
    /// The version of USB, in binary-coded decimal.
    pub usb_version: u16,
    /// The class, or 0 if each interface has its own.
    pub class: u8,
    pub subclass: u8,
    pub protocol: u8,
    /// The bytes of a packet of endpoint 0.
    pub max_packet_size0: u8,
    pub vendor: u16,
    pub product: u16,
    /// The version of the device, in binary-coded decimal.
    pub version: u16,
    /// The indexes of its strings, 0 for one that it doesn't have.
    pub manufacturer_name: u8,
    pub product_name: u8,
    pub serial_number: u8,
    pub configurations: u8,
}

impl Device {
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        let bytes = Descriptor::expect(bytes, kind::DEVICE, DEVICE_LEN)?.bytes;
        Ok(Self {
            usb_version: word(bytes, 2)?,
            class: bytes[4],
            subclass: bytes[5],
            protocol: bytes[6],
            max_packet_size0: max_packet_size0(bytes)?,
            vendor: word(bytes, 8)?,
            product: word(bytes, 10)?,
            version: word(bytes, 12)?,
            manufacturer_name: bytes[14],
            product_name: bytes[15],
            serial_number: bytes[16],
            configurations: bytes[17],
        })
    }
}

/// The bytes of a packet of endpoint 0, from the first eight bytes of the device
/// descriptor: all that can be read before it is known.
pub fn max_packet_size0(start: &[u8]) -> Result<u8> {
    let start: &[u8; 8] = start.first_chunk().ok_or(Error::Truncated)?;
    if start[1] != kind::DEVICE {
        return Err(Error::WrongKind);
    }
    if usize::from(start[0]) < DEVICE_LEN {
        return Err(Error::BadLength);
    }
    match start[7] {
        size @ (8 | 16 | 32 | 64) => Ok(size),
        _ => Err(Error::BadValue),
    }
}

/// A configuration, with the interfaces that come with it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Configuration<'a> {
    /// What chooses it in a request.
    pub value: u8,
    /// The index of its string, or 0.
    pub name: u8,
    pub is_self_powered: bool,
    pub can_wake_host: bool,
    /// The most that it takes from the bus.
    pub max_power_ma: u16,
    body: &'a [u8],
}

impl<'a> Configuration<'a> {
    /// The length of the whole, from the first nine bytes.
    pub fn total_len(start: &[u8]) -> Result<u16> {
        let start: &[u8; CONFIGURATION_LEN] = start.first_chunk().ok_or(Error::Truncated)?;
        if start[1] != kind::CONFIGURATION {
            return Err(Error::WrongKind);
        }
        let total = word(start, 2)?;
        let is_sound = usize::from(start[0]) >= CONFIGURATION_LEN && total >= start[0].into();
        if is_sound { Ok(total) } else { Err(Error::BadLength) }
    }

    /// Read all of a configuration.  What follows its length is ignored.  Every descriptor
    /// in it is looked at, so what the iterators give is sound.
    pub fn parse(bytes: &'a [u8]) -> Result<Self> {
        let total_len = Self::total_len(bytes)?;
        let all = bytes.get(..usize::from(total_len)).ok_or(Error::Truncated)?;
        let head = Descriptor::first(all)?.bytes;
        let body = &all[head.len()..];
        for descriptor in Descriptors::new(body) {
            let descriptor = descriptor?;
            match descriptor.kind {
                kind::INTERFACE => {
                    descriptor.at_least(INTERFACE_LEN)?;
                }
                kind::ENDPOINT => {
                    Endpoint::read(descriptor)?;
                }
                _ => {}
            }
        }
        Ok(Self {
            value: head[5],
            name: head[6],
            is_self_powered: head[7] & 1 << 6 != 0,
            can_wake_host: head[7] & 1 << 5 != 0,
            max_power_ma: 2 * u16::from(head[8]),
            body,
        })
    }

    /// Its interfaces in the order that the device has them, each alternate setting as one.
    pub fn interfaces(&self) -> impl Iterator<Item = Interface<'a>> + use<'a> {
        let mut rest = self.body;
        core::iter::from_fn(move || {
            while let Ok(descriptor) = Descriptor::first(rest) {
                let after = &rest[descriptor.bytes.len()..];
                rest = after;
                if descriptor.kind != kind::INTERFACE {
                    continue;
                }
                let mut len = 0;
                for next in Descriptors::new(after).map_while(Result::ok) {
                    if next.kind == kind::INTERFACE {
                        break;
                    }
                    len += next.bytes.len();
                }
                let body;
                (body, rest) = after.split_at(len);
                return Interface::read(descriptor, body).ok();
            }
            None
        })
    }
}

/// One setting of an interface, with its endpoints.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Interface<'a> {
    pub number: u8,
    /// 0 is the setting that a device starts with.
    pub alternate: u8,
    pub class: u8,
    pub subclass: u8,
    pub protocol: u8,
    /// The index of its string, or 0.
    pub name: u8,
    body: &'a [u8],
}

impl<'a> Interface<'a> {
    fn read(descriptor: Descriptor<'a>, body: &'a [u8]) -> Result<Self> {
        let bytes = descriptor.at_least(INTERFACE_LEN)?.bytes;
        Ok(Self {
            number: bytes[2],
            alternate: bytes[3],
            class: bytes[5],
            subclass: bytes[6],
            protocol: bytes[7],
            name: bytes[8],
            body,
        })
    }

    /// Whether it is a keyboard that has the boot protocol.
    pub fn is_boot_keyboard(&self) -> bool {
        self.is_boot(HID_PROTOCOL_KEYBOARD)
    }

    /// Whether it is a mouse that has the boot protocol.
    pub fn is_boot_mouse(&self) -> bool {
        self.is_boot(HID_PROTOCOL_MOUSE)
    }

    fn is_boot(&self, protocol: u8) -> bool {
        (self.class, self.subclass, self.protocol) == (CLASS_HID, HID_SUBCLASS_BOOT, protocol)
    }

    /// All descriptors that follow the interface's own, up to the next interface.
    pub fn descriptors(&self) -> impl Iterator<Item = Descriptor<'a>> + use<'a> {
        Descriptors::new(self.body).map_while(Result::ok)
    }

    pub fn endpoints(&self) -> impl Iterator<Item = Endpoint> + use<'a> {
        self.descriptors()
            .filter(|descriptor| descriptor.kind == kind::ENDPOINT)
            .filter_map(|descriptor| Endpoint::read(descriptor).ok())
    }

    /// The first interrupt endpoint that sends to the host: a HID device's reports, or a
    /// hub's changes.
    pub fn interrupt_in(&self) -> Option<Endpoint> {
        self.endpoints().find(|endpoint| {
            (endpoint.transfer, endpoint.direction) == (Transfer::Interrupt, Direction::In)
        })
    }

    /// Its HID descriptor, if it has one.
    pub fn hid(&self) -> Result<Option<Hid>> {
        let descriptor = self.descriptors().find(|descriptor| descriptor.kind == kind::HID);
        descriptor.map(|descriptor| Hid::parse(descriptor.bytes)).transpose()
    }
}

/// How an endpoint moves data.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transfer {
    Control,
    Isochronous,
    Bulk,
    Interrupt,
}

/// Which way data goes, as the host sees it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Direction {
    Out,
    In,
}

/// An endpoint of an interface.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Endpoint {
    /// 1 to 15.
    pub number: u8,
    pub direction: Direction,
    pub transfer: Transfer,
    /// The bytes of a packet, 0 to 2047, though no speed allows more than 1024.
    pub max_packet_size: u16,
    /// Further transactions in a microframe, 0 to 3, though 3 is reserved.  Only high speed
    /// has them.
    pub additional_transactions: u8,
    /// As it is in the descriptor: what it means depends on the speed, and it can be 0,
    /// which no period is.  [`Endpoint::period`] makes sense of it.
    pub interval: u8,
}

impl Endpoint {
    fn read(descriptor: Descriptor<'_>) -> Result<Self> {
        let bytes = descriptor.at_least(ENDPOINT_LEN)?.bytes;
        let number = bytes[2] & 0x0f;
        if number == 0 {
            return Err(Error::BadValue);
        }
        let size = word(bytes, 4)?;
        Ok(Self {
            number,
            direction: if bytes[2] & 0x80 == 0 { Direction::Out } else { Direction::In },
            transfer: match bytes[3] & 3 {
                0 => Transfer::Control,
                1 => Transfer::Isochronous,
                2 => Transfer::Bulk,
                _ => Transfer::Interrupt,
            },
            max_packet_size: size & 0x7ff,
            additional_transactions: (size >> 11 & 3) as u8,
            interval: bytes[6],
        })
    }

    /// The time from one transfer to the next, in microframes of 125 µs: 1 to 32768, or to
    /// 262144 for isochronous transfers at full speed.  An interval that the specification
    /// doesn't allow counts as the nearest that it does.  Endpoints that have no period
    /// give nothing: control, bulk, and isochronous at low speed.
    pub fn period(&self, speed: Speed) -> Option<u32> {
        const FRAME: u32 = 8;
        let exponent = self.interval.clamp(1, 16) - 1;
        match (self.transfer, speed) {
            (Transfer::Control | Transfer::Bulk, _) => None,
            (Transfer::Isochronous, Speed::Low) => None,
            (_, Speed::High) => Some(1 << exponent),
            (Transfer::Isochronous, Speed::Full) => Some(FRAME << exponent),
            (Transfer::Interrupt, _) => Some(FRAME * u32::from(self.interval.max(1))),
        }
    }

    /// The most bytes that it moves in a period: a packet, or up to three at high speed.  It
    /// is 0 if the device says that its packets are, and nothing without a period.
    ///
    /// The size of a packet is the device's word, and isn't checked.  An interrupt endpoint
    /// may have 8 bytes at low speed, 64 at full speed and 1024 at high speed, and an
    /// isochronous one 1023 at full speed and 1024 at high speed.
    pub fn bytes_per_period(&self, speed: Speed) -> Option<u16> {
        self.period(speed)?;
        let more = if speed == Speed::High { self.additional_transactions.min(2) } else { 0 };
        Some(self.max_packet_size * (1 + u16::from(more)))
    }

    /// Its number and direction as descriptors and requests have them.
    pub fn address(&self) -> u8 {
        self.number | if self.direction == Direction::In { 0x80 } else { 0 }
    }
}

/// What HID says of an interface.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Hid {
    /// The version of HID, in binary-coded decimal.  Devices get it wrong.
    pub version: u16,
    /// The country that the keys are printed for, or 0.
    pub country: u8,
    /// The length of the report descriptor.
    pub report_descriptor_len: u16,
}

impl Hid {
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        let bytes = Descriptor::expect(bytes, kind::HID, HID_LIST + HID_ENTRY_LEN)?.bytes;
        let list = bytes[HID_LIST..]
            .get(..usize::from(bytes[5]) * HID_ENTRY_LEN)
            .ok_or(Error::BadLength)?;
        let (list, _) = list.as_chunks::<HID_ENTRY_LEN>();
        let report = list.iter().find(|entry| entry[0] == kind::REPORT).ok_or(Error::BadValue)?;
        Ok(Self {
            version: word(bytes, 2)?,
            country: bytes[4],
            report_descriptor_len: word(report, 1)?,
        })
    }
}

/// A string of a device, or the list of its languages, which is string 0.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StringDescriptor<'a> {
    units: &'a [[u8; 2]],
}

impl<'a> StringDescriptor<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self> {
        let units = &Descriptor::expect(bytes, kind::STRING, HEADER_LEN)?.bytes[HEADER_LEN..];
        match units.as_chunks() {
            (units, []) => Ok(Self { units }),
            _ => Err(Error::BadLength),
        }
    }

    /// The languages, if this is string 0.
    pub fn languages(&self) -> impl Iterator<Item = u16> + use<'a> {
        self.units.iter().map(|&unit| u16::from_le_bytes(unit))
    }

    /// The characters.  What is none, and any control character, is U+FFFD, so that the
    /// string can be printed.
    pub fn chars(&self) -> impl Iterator<Item = char> + use<'a> {
        char::decode_utf16(self.languages())
            .map(|c| c.ok().filter(|c| !c.is_control()).unwrap_or(char::REPLACEMENT_CHARACTER))
    }
}
