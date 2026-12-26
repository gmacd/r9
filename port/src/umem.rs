//! The checked user memory access: the only way the kernel reads and
//! writes a user process's memory.  The copies validate the whole range
//! against the calling process's segments and their permissions before
//! touching it; the string read checks each byte's address as it reads it
//! and stops at the null, so only the bytes a string touches are checked.
//! A range that wraps or falls outside the segments is refused.
//!
//! The access itself is a plain copy while the process's address space is
//! loaded, as the machine's trap path keeps it for a system call: a fault
//! in the kernel on a user address that passed validation is a kernel bug
//! and may panic.  The caller must therefore run with the process's
//! address space loaded.

use crate::proc;
use crate::segment::Segments;

/// Copy `dst.len()` bytes of user memory at `user_addr` into `dst`: the
/// whole range is checked against the calling process's segments before
/// the first byte is read.  A range that wraps or falls outside the
/// segments is refused.  Reads need no permission: every mapped user page
/// is readable.
pub fn copy_in(user_addr: usize, dst: &mut [u8]) -> crate::Result<()> {
    check_range(&proc::current_segments(), user_addr, dst.len(), false)?;
    if dst.is_empty() {
        return Ok(());
    }
    // SAFETY: the range was just checked to lie in the calling process's
    // segments, and the caller runs with the process's address space
    // loaded, so the read stays inside mapped user memory.  A fault on an
    // address that passed the check is a kernel bug and may panic.
    unsafe { core::ptr::copy_nonoverlapping(user_addr as *const u8, dst.as_mut_ptr(), dst.len()) };
    Ok(())
}

/// Copy `src` into user memory at `user_addr`: the whole range is checked
/// against the calling process's segments and their write permission
/// before the first byte is written, so a write to a text segment is
/// refused.  A range that wraps or falls outside the segments is refused.
pub fn copy_out(user_addr: usize, src: &[u8]) -> crate::Result<()> {
    check_range(&proc::current_segments(), user_addr, src.len(), true)?;
    if src.is_empty() {
        return Ok(());
    }
    // SAFETY: the range was just checked to lie in the calling process's
    // segments and to allow writes, and the caller runs with the process's
    // address space loaded, so the write stays inside mapped user memory.
    // A fault on an address that passed the check is a kernel bug and may
    // panic.
    unsafe { core::ptr::copy_nonoverlapping(src.as_ptr(), user_addr as *mut u8, src.len()) };
    Ok(())
}

/// Read the string at `user_addr` into `buf`, up to `buf`'s length and up
/// to the null byte that ends the string, which is not copied: each byte's
/// address is checked against the calling process's segments as it is
/// read, and the read stops at the null, so a string that ends within the
/// segments is read even when `buf` reaches past them.  A string that runs
/// off the segments or an address that wraps is refused.  Returns the
/// number of bytes read.
pub fn read_string(user_addr: usize, buf: &mut [u8]) -> crate::Result<usize> {
    read_string_in(&proc::current_segments(), user_addr, buf)
}

/// Read the string at `user_addr` into `buf` against `segments`, checking
/// each byte's address as it is read and stopping at the null, so only the
/// bytes the string touches are checked.  Returns the number of bytes
/// read, or an error when the string runs off the segments or the address
/// wraps.
fn read_string_in(segments: &Segments, user_addr: usize, buf: &mut [u8]) -> crate::Result<usize> {
    // SAFETY: each byte is checked to lie in the calling process's
    // segments just before it is read, and the caller runs with the
    // process's address space loaded, so the reads stay inside mapped
    // user memory.  A fault on an address that passed the check is a
    // kernel bug and may panic.
    unsafe {
        let mut len = 0;
        while len < buf.len() {
            let addr = user_addr.checked_add(len).ok_or("umem: range wraps")?;
            if segments.find(addr).is_none() {
                return Err("umem: address outside segments");
            }
            let byte = addr as *const u8;
            let b = byte.read_unaligned();
            if b == 0 {
                break;
            }
            buf[len] = b;
            len += 1;
        }
        Ok(len)
    }
}

/// Whether `[addr, addr + len)` passes the check: the range does not wrap,
/// every address of it lies in one of `segments`, and `write` asks that
/// every segment the range touches allows writes, which text does not.  A
/// zero length touches no address and passes wherever it sits.
fn check_range(segments: &Segments, addr: usize, len: usize, write: bool) -> crate::Result<()> {
    if len == 0 {
        return Ok(());
    }
    let end = addr.checked_add(len).ok_or("umem: range wraps")?;
    let mut pos = addr;
    while pos < end {
        let seg = segments.find(pos).ok_or("umem: address outside segments")?;
        if write && !seg.perms.write {
            return Err("umem: segment is not writable");
        }
        pos = seg.top;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::segment::{Kind, Perms, Segment};

    /// The segments the range checks run against: a text page at 0x1000
    /// and a data page right above it, the two adjacent segments a range
    /// can span.
    fn segments() -> Segments {
        let mut segs = Segments::new();
        segs.push(Segment::new(Kind::Text, 0x1000, 0x2000, Perms::of(Kind::Text))).unwrap();
        segs.push(Segment::new(Kind::Data, 0x2000, 0x3000, Perms::of(Kind::Data))).unwrap();
        segs
    }

    /// A range inside one segment passes the check.
    #[test]
    fn range_inside_one_segment_passes() {
        assert!(check_range(&segments(), 0x1800, 0x100, false).is_ok());
        assert!(check_range(&segments(), 0x2000, 0x800, false).is_ok());
    }

    /// A range that spans two adjacent segments passes when both are held:
    /// the check walks the segments the range covers, not one segment at a
    /// time.
    #[test]
    fn range_spanning_two_adjacent_segments_passes() {
        assert!(check_range(&segments(), 0x1800, 0x1000, false).is_ok());
        assert!(check_range(&segments(), 0x1000, 0x2000, false).is_ok());
    }

    /// A range that runs off the end of the segments is refused, whether
    /// the end is the last segment's top or a gap the segments do not
    /// cover.
    #[test]
    fn range_off_the_end_is_refused() {
        assert!(check_range(&segments(), 0x2800, 0x1000, false).is_err());
        assert!(check_range(&segments(), 0x2000, 0x2000, false).is_err());
    }

    /// A range that wraps the address space is refused, whatever its
    /// length.
    #[test]
    fn range_that_wraps_is_refused() {
        assert!(check_range(&segments(), usize::MAX - 0x100, 0x200, false).is_err());
        assert!(check_range(&segments(), 0x1000, usize::MAX, false).is_err());
    }

    /// A zero length touches no address and passes the check wherever it
    /// sits, even outside the segments.
    #[test]
    fn zero_length_passes() {
        assert!(check_range(&segments(), 0x1000, 0, false).is_ok());
        assert!(check_range(&segments(), 0x9000, 0, false).is_ok());
        assert!(check_range(&segments(), usize::MAX, 0, true).is_ok());
    }

    /// A write to a text segment is refused, for a range inside it and for
    /// a range that spans it with a writable segment; a write that stays
    /// inside the data segment passes.
    #[test]
    fn write_to_text_is_refused() {
        assert!(check_range(&segments(), 0x1000, 0x100, true).is_err());
        assert!(check_range(&segments(), 0x1800, 0x1000, true).is_err());
        assert!(check_range(&segments(), 0x2000, 0x800, true).is_ok());
    }

    /// A range outside every segment is refused, below the first segment
    /// as well as above the last.
    #[test]
    fn range_outside_every_segment_is_refused() {
        assert!(check_range(&segments(), 0x0, 0x1000, false).is_err());
        assert!(check_range(&segments(), 0x0800, 0x1000, false).is_err());
        assert!(check_range(&segments(), 0x3000, 0x100, false).is_err());
        assert!(check_range(&segments(), 0x0800, 0x2800, false).is_err());
    }

    /// A string that ends at the last byte of a segment is read, even
    /// though a whole-window check from its start would run far past the
    /// segment's end: the read checks each byte as it reads it and stops
    /// at the null, so only the bytes the string touches are checked.
    #[test]
    fn read_string_takes_a_string_ending_at_the_segment_end() {
        let mem: [u8; 6] = [0x11, 0x22, b'a', b'b', b'c', 0];
        let base = mem.as_ptr() as usize;
        let mut segs = Segments::new();
        segs.push(Segment::new(Kind::Data, base, base + mem.len(), Perms::of(Kind::Data))).unwrap();

        let mut buf = [0xeeu8; 64];
        let len = read_string_in(&segs, base + 2, &mut buf).unwrap();
        assert_eq!(len, 3);
        assert_eq!(&buf[..len], b"abc");
    }

    /// A string that runs off the end of a segment is refused: the read
    /// stops at the first byte whose address lies outside every segment,
    /// before that byte is touched.
    #[test]
    fn read_string_refuses_a_string_running_off_the_end() {
        let mem = [b'a'; 8];
        let base = mem.as_ptr() as usize;
        let mut segs = Segments::new();
        segs.push(Segment::new(Kind::Data, base, base + mem.len(), Perms::of(Kind::Data))).unwrap();

        let mut buf = [0xeeu8; 64];
        assert!(read_string_in(&segs, base, &mut buf).is_err());
    }
}
