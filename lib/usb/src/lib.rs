//! What USB devices say, without the bus that they say it on: descriptors, the requests
//! that ask for them, the reports of keyboards and mice, and the characters that keys
//! stand for.  `spike/reference/usb.md` has the documents that this follows.
//!
//! A driver reads a configuration with [`Configuration`], picks an interface, reads its
//! report descriptor and makes a [`ReportMap`] of it, or takes that of the boot protocol.
//! [`Packets`] puts the reports together.  Then each report goes to [`Keyboard::update`], which says what keys have changed, or
//! to [`ReportMap::pointer`].  [`KeyState`] keeps the modifiers and locks, and a
//! [`Layout`] turns a key into a [`Key`].  [`Typist`] does all of that for a keyboard, and gives
//! the messages that r9's input device takes.  [`Debounce`] tells when a new device can be reset.
//!
//! # Bounds
//!
//! All bytes come from a device that may be broken or hostile.  Any bytes give a value or
//! an [`Error`].  Nothing is allocated.
//!
//! | What | Limit |
//! |---|---|
//! | a configuration | the 65535 bytes that its length can say |
//! | a report descriptor | [`REPORT_DESCRIPTOR_MAX`] bytes |
//! | a report, with its ID | [`REPORT_MAX`] bytes |
//! | the fields that matter in a [`ReportMap`] | [`FIELDS_MAX`] |
//! | the reports of an interface that have keys | [`KEY_REPORTS_MAX`] |
//! | Push items without their Pop | [`STACK_MAX`] |
//! | the runs of usages before one main item | [`USAGES_MAX`]; those after are not known |
//! | buttons | [`BUTTONS_MAX`]; those after are not reported |
//!
//! Reading a descriptor takes time in proportion to its length, and a report to the
//! number of fields times the length of the report.

#![no_std]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

mod debounce;
mod descriptor;
mod error;
mod hub;
mod keyboard;
mod keymap;
mod packets;
mod report;
mod request;
#[cfg(test)]
mod tests;
mod typing;

pub use debounce::{DEBOUNCE_MAX_MS, DEBOUNCE_MS, Debounce};
pub use descriptor::{
    CLASS_HID, CLASS_HUB, Configuration, Descriptor, Descriptors, Device, Direction, Endpoint, Hid,
    Interface, StringDescriptor, Transfer, kind, max_packet_size0,
};
pub use error::Error;
pub use hub::{HubDescriptor, HubStatus, PortFeature, PortStatus, PowerSwitching, Speed, changes};
pub use keyboard::{Changes, KeyEvent, KeySet, Keyboard};
pub use keymap::{Key, KeyState, Layout};
pub use packets::{PACKET_MAX, Packets};
pub use report::{
    Axis, BUTTONS_MAX, FIELDS_MAX, KEY_REPORTS_MAX, Pointer, REPORT_DESCRIPTOR_MAX, REPORT_MAX,
    ReportMap, STACK_MAX, USAGES_MAX,
};
pub use request::{HubFeature, Protocol, ReportKind, Setup};
pub use typing::{KEYS_MAX, SOURCES_MAX, Typist};

/// The result of reading what a device sent.
pub type Result<T> = core::result::Result<T, Error>;

/// The little-endian word at `at`.
fn word(bytes: &[u8], at: usize) -> Result<u16> {
    match bytes.get(at..).and_then(|rest| rest.first_chunk()) {
        Some(word) => Ok(u16::from_le_bytes(*word)),
        None => Err(Error::Truncated),
    }
}
