//! Reports from the packets that they come in.

use crate::report::{REPORT_MAX, ReportMap};

/// The most bytes of a packet of an interrupt endpoint.
pub const PACKET_MAX: usize = 1024;

/// Puts together the reports of an endpoint.  One that is longer than a packet comes in several.
/// The last is shorter than the others, or ends where [`ReportMap`] says that this report does.
pub struct Packets {
    bytes: [u8; REPORT_MAX + PACKET_MAX],
    len: usize,
    max_packet_size: usize,
}

impl Packets {
    pub const fn new(max_packet_size: u16) -> Self {
        Self {
            bytes: [0; REPORT_MAX + PACKET_MAX],
            len: 0,
            max_packet_size: max_packet_size as usize,
        }
    }

    /// Where the next packet goes, which has room for any.
    pub fn room(&mut self) -> &mut [u8] {
        &mut self.bytes[self.len..]
    }

    /// Take the packet of `len` bytes that was put in [`Packets::room`], and return the report
    /// that it ends, if it ends one that isn't empty.
    pub fn add(&mut self, map: &ReportMap, len: usize) -> Option<&[u8]> {
        self.len = self.bytes.len().min(self.len + len);
        if len == self.max_packet_size && self.len < map.len_of(&self.bytes) {
            return None;
        }
        let whole = &self.bytes[..core::mem::take(&mut self.len)];
        (!whole.is_empty()).then_some(whole)
    }

    /// Forget what has come of a report.
    pub fn clear(&mut self) {
        self.len = 0;
    }
}
