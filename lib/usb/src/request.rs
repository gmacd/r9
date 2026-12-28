//! The requests that a driver sends to endpoint 0.

use crate::descriptor::kind;
use crate::hub::PortFeature;

const TO_HOST: u8 = 0x80;
const CLASS: u8 = 0x20;
const INTERFACE: u8 = 1;
const ENDPOINT: u8 = 2;
const PORT: u8 = 3;

const GET_STATUS: u8 = 0;
const CLEAR_FEATURE: u8 = 1;
const SET_FEATURE: u8 = 3;
const GET_DESCRIPTOR: u8 = 6;
const SET_CONFIGURATION: u8 = 9;
const SET_INTERFACE: u8 = 11;

const HID_GET_REPORT: u8 = 0x01;
const HID_GET_PROTOCOL: u8 = 0x03;
const HID_SET_REPORT: u8 = 0x09;
const HID_SET_IDLE: u8 = 0x0a;
const HID_SET_PROTOCOL: u8 = 0x0b;

const ENDPOINT_HALT: u16 = 0;

/// The bytes that a hub's or a port's status takes.
const STATUS_LEN: u16 = 4;

/// The packet that begins a control transfer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Setup {
    pub request_type: u8,
    pub request: u8,
    pub value: u16,
    pub index: u16,
    /// The bytes of data that follow, or the most that the device may send.
    pub len: u16,
}

/// The two sets of reports that a boot device has.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Protocol {
    Boot = 0,
    Report = 1,
}

/// The kinds of report.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReportKind {
    Input = 1,
    Output = 2,
    Feature = 3,
}

/// What a host clears of a hub, to say that it has seen the change.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HubFeature {
    LocalPowerChange = 0,
    OverCurrentChange = 1,
}

/// Two bytes as one of the packet's words.
fn pair(high: u8, low: u8) -> u16 {
    u16::from_be_bytes([high, low])
}

impl Setup {
    const fn new(request_type: u8, request: u8, value: u16, index: u16, len: u16) -> Self {
        Self { request_type, request, value, index, len }
    }

    /// The packet as it is on the bus.
    pub fn to_bytes(self) -> [u8; 8] {
        let [value, index, len] = [self.value, self.index, self.len].map(u16::to_le_bytes);
        [self.request_type, self.request, value[0], value[1], index[0], index[1], len[0], len[1]]
    }

    /// Whether the data goes to the host.
    pub fn is_to_host(self) -> bool {
        self.request_type & TO_HOST != 0
    }

    pub fn device_descriptor(len: u16) -> Self {
        Self::new(TO_HOST, GET_DESCRIPTOR, pair(kind::DEVICE, 0), 0, len)
    }

    /// The configuration at `index`, which counts from 0 and is not its value.
    pub fn configuration_descriptor(index: u8, len: u16) -> Self {
        Self::new(TO_HOST, GET_DESCRIPTOR, pair(kind::CONFIGURATION, index), 0, len)
    }

    /// The string at `index` in `language`; both are 0 for the list of languages.
    pub fn string_descriptor(index: u8, language: u16, len: u16) -> Self {
        Self::new(TO_HOST, GET_DESCRIPTOR, pair(kind::STRING, index), language, len)
    }

    /// Take the configuration that has `value`.
    pub fn set_configuration(value: u8) -> Self {
        Self::new(0, SET_CONFIGURATION, value.into(), 0, 0)
    }

    pub fn set_interface(interface: u8, alternate: u8) -> Self {
        Self::new(INTERFACE, SET_INTERFACE, alternate.into(), interface.into(), 0)
    }

    /// End the halt of the endpoint at `address`, which has its direction.
    pub fn clear_halt(address: u8) -> Self {
        Self::new(ENDPOINT, CLEAR_FEATURE, ENDPOINT_HALT, address.into(), 0)
    }

    pub fn report_descriptor(interface: u8, len: u16) -> Self {
        let value = pair(kind::REPORT, 0);
        Self::new(TO_HOST | INTERFACE, GET_DESCRIPTOR, value, interface.into(), len)
    }

    /// Ask for a report; `id` is 0 if the device has no IDs.
    pub fn get_report(interface: u8, kind: ReportKind, id: u8, len: u16) -> Self {
        let value = pair(kind as u8, id);
        Self::new(TO_HOST | CLASS | INTERFACE, HID_GET_REPORT, value, interface.into(), len)
    }

    /// Send a report, such as a keyboard's lights; `id` is 0 if the device has no IDs.
    pub fn set_report(interface: u8, kind: ReportKind, id: u8, len: u16) -> Self {
        let value = pair(kind as u8, id);
        Self::new(CLASS | INTERFACE, HID_SET_REPORT, value, interface.into(), len)
    }

    /// Repeat a report that hasn't changed after `duration` times 4 ms, or never if it is
    /// 0.  An `id` of 0 is all reports.
    pub fn set_idle(interface: u8, duration: u8, id: u8) -> Self {
        Self::new(CLASS | INTERFACE, HID_SET_IDLE, pair(duration, id), interface.into(), 0)
    }

    /// Ask for the protocol, one byte with [`Protocol`]'s value.
    pub fn get_protocol(interface: u8) -> Self {
        Self::new(TO_HOST | CLASS | INTERFACE, HID_GET_PROTOCOL, 0, interface.into(), 1)
    }

    pub fn set_protocol(interface: u8, protocol: Protocol) -> Self {
        Self::new(CLASS | INTERFACE, HID_SET_PROTOCOL, protocol as u16, interface.into(), 0)
    }

    pub fn hub_descriptor(len: u16) -> Self {
        Self::new(TO_HOST | CLASS, GET_DESCRIPTOR, pair(kind::HUB, 0), 0, len)
    }

    pub fn hub_status() -> Self {
        Self::new(TO_HOST | CLASS, GET_STATUS, 0, 0, STATUS_LEN)
    }

    pub fn clear_hub_feature(feature: HubFeature) -> Self {
        Self::new(CLASS, CLEAR_FEATURE, feature as u16, 0, 0)
    }

    /// The state of `port`, which counts from 1.
    pub fn port_status(port: u8) -> Self {
        Self::new(TO_HOST | CLASS | PORT, GET_STATUS, 0, port.into(), STATUS_LEN)
    }

    pub fn set_port_feature(port: u8, feature: PortFeature) -> Self {
        Self::new(CLASS | PORT, SET_FEATURE, feature as u16, port.into(), 0)
    }

    pub fn clear_port_feature(port: u8, feature: PortFeature) -> Self {
        Self::new(CLASS | PORT, CLEAR_FEATURE, feature as u16, port.into(), 0)
    }
}
