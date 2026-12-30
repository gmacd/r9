//! The checked user memory access: the only way the kernel reads and
//! writes a user process's memory.  The copies validate the whole range
//! against the calling process's segments and their permissions before
//! touching it.  A range that wraps, falls outside the segments or starts
//! below [`UZERO`] is refused, so no copy has a null user address.
//!
//! The access itself is a plain copy while the process's address space is
//! loaded, as the machine's trap path keeps it for a system call: a fault
//! in the kernel on a user address that passed validation is a kernel bug
//! and may panic.  The caller must therefore run with the process's
//! address space loaded.
//!
//! A page that a fork left in several spaces is read-only until one of them writes it.
//! The kernel does not wait for the fault: it has each page of the range be the process's
//! own before it writes the first byte.

use crate::arch::{Owned, own_page};
use crate::dev::{ERR_BADADDR, ERR_NOMEM};
use crate::mem::PAGE_SIZE_4K;
use crate::proc;
use crate::segment::{Segment, UZERO};

/// Copy `dst.len()` bytes of user memory at `user_addr` into `dst`: the
/// whole range is checked against the calling process's segments before
/// the first byte is read.  A range that wraps or falls outside the
/// segments is refused.  Reads need no permission: every mapped user page
/// is readable.
pub fn copy_in(user_addr: usize, dst: &mut [u8]) -> crate::Result<()> {
    check_current(user_addr, dst.len(), false)?;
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
/// refused.  A range that wraps or falls outside the segments is refused.  Fails as
/// [`check_writable`] does, with nothing written.
pub fn copy_out(user_addr: usize, src: &[u8]) -> crate::Result<()> {
    check_writable(user_addr, src.len())?;
    if src.is_empty() {
        return Ok(());
    }
    // SAFETY: the range was just checked to lie in the calling process's
    // segments and to allow writes, its pages are the process's own, and the
    // caller runs with the process's address space loaded, so the write
    // stays inside mapped user memory that is writable.
    // A fault on an address that passed the check is a kernel bug and may
    // panic.
    unsafe { core::ptr::copy_nonoverlapping(src.as_ptr(), user_addr as *mut u8, src.len()) };
    Ok(())
}

/// Check that `[user_addr, user_addr + len)` is user memory the calling
/// process may write: the range does not wrap, every address of it lies in
/// one of the caller's segments, and every segment it touches allows
/// writes.  A zero length touches no address and passes wherever it sits.
/// A range that fails gives [`ERR_BADADDR`].
///
/// The pages of the range that other spaces have too are copied, which gives
/// [`ERR_NOMEM`] when there is no memory for that.  Only a fork of the process
/// itself shares them again, so once this has passed, a copy-out to the range in
/// the same system call does not fail, however long the call sleeps in between.
/// What the program sees in its memory does not change.
pub fn check_writable(user_addr: usize, len: usize) -> crate::Result<()> {
    check_current(user_addr, len, true).map_err(|_| ERR_BADADDR)?;
    let first = user_addr - user_addr % PAGE_SIZE_4K;
    for page in (first..user_addr + len).step_by(PAGE_SIZE_4K).filter(|_| len > 0) {
        match own_page(page) {
            Owned::Yes => {}
            Owned::NotWritable => return Err(ERR_BADADDR),
            Owned::NoMemory => return Err(ERR_NOMEM),
        }
    }
    Ok(())
}

/// [`check_range`] with the segments of the calling process.
fn check_current(addr: usize, len: usize, write: bool) -> crate::Result<()> {
    #[cfg(test)]
    assert_own_space();
    proc::with_layout(|layout| check_range(|at| layout.find(at), addr, len, write))
}

/// Check that no other process's space, or one that is being built, is loaded for a copy.
#[cfg(test)]
fn assert_own_space() {
    let loaded = crate::arch::test_loaded_aspace();
    assert!(loaded.is_none() || loaded == proc::current_aspace(), "a copy in another's space");
}

/// Whether `[addr, addr + len)` passes the check: the range does not wrap or
/// start below [`UZERO`], whatever the segments say,
/// `find` gives a segment for every address of it, and `write` asks that
/// every segment the range touches allows writes, which text does not.  A
/// zero length touches no address and passes wherever it sits.
fn check_range<'a>(
    find: impl Fn(usize) -> Option<&'a Segment>,
    addr: usize,
    len: usize,
    write: bool,
) -> crate::Result<()> {
    if len == 0 {
        return Ok(());
    }
    let end = addr.checked_add(len).ok_or("umem: range wraps")?;
    if addr < UZERO {
        return Err("umem: address below user memory");
    }
    let mut pos = addr;
    while pos < end {
        let seg = find(pos).ok_or("umem: address outside segments")?;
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
    use crate::segment::{Kind, Perms, Segments};

    fn check_range(segs: &Segments, addr: usize, len: usize, write: bool) -> crate::Result<()> {
        super::check_range(|at| segs.find(at), addr, len, write)
    }

    /// The segments the range checks run against: a text page at 0x1_1000
    /// and a data page right above it, the two adjacent segments a range
    /// can span.
    fn segments() -> Segments {
        let mut segs = Segments::new();
        segs.push(Segment::new(Kind::Text, 0x1_1000, 0x1_2000, Perms::of(Kind::Text))).unwrap();
        segs.push(Segment::new(Kind::Data, 0x1_2000, 0x1_3000, Perms::of(Kind::Data))).unwrap();
        segs
    }

    /// A range inside one segment passes the check.
    #[test]
    fn range_inside_one_segment_passes() {
        assert!(check_range(&segments(), 0x1_1800, 0x100, false).is_ok());
        assert!(check_range(&segments(), 0x1_2000, 0x800, false).is_ok());
    }

    /// A range that spans two adjacent segments passes when both are held:
    /// the check walks the segments the range covers, not one segment at a
    /// time.
    #[test]
    fn range_spanning_two_adjacent_segments_passes() {
        assert!(check_range(&segments(), 0x1_1800, 0x1000, false).is_ok());
        assert!(check_range(&segments(), 0x1_1000, 0x2000, false).is_ok());
    }

    /// A range that runs off the end of the segments is refused, whether
    /// the end is the last segment's top or a gap the segments do not
    /// cover.
    #[test]
    fn range_off_the_end_is_refused() {
        assert!(check_range(&segments(), 0x1_2800, 0x1000, false).is_err());
        assert!(check_range(&segments(), 0x1_2000, 0x2000, false).is_err());
    }

    /// A range that wraps the address space is refused, whatever its
    /// length.
    #[test]
    fn range_that_wraps_is_refused() {
        assert!(check_range(&segments(), usize::MAX - 0x100, 0x200, false).is_err());
        assert!(check_range(&segments(), 0x1_1000, usize::MAX, false).is_err());
    }

    /// A zero length touches no address and passes the check wherever it
    /// sits, even outside the segments.
    #[test]
    fn zero_length_passes() {
        assert!(check_range(&segments(), 0x1_1000, 0, false).is_ok());
        assert!(check_range(&segments(), 0x1_9000, 0, false).is_ok());
        assert!(check_range(&segments(), usize::MAX, 0, true).is_ok());
    }

    /// A write to a text segment is refused, for a range inside it and for
    /// a range that spans it with a writable segment; a write that stays
    /// inside the data segment passes.
    #[test]
    fn write_to_text_is_refused() {
        assert!(check_range(&segments(), 0x1_1000, 0x100, true).is_err());
        assert!(check_range(&segments(), 0x1_1800, 0x1000, true).is_err());
        assert!(check_range(&segments(), 0x1_2000, 0x800, true).is_ok());
    }

    /// A range outside every segment is refused, below the first segment
    /// as well as above the last.
    #[test]
    fn range_outside_every_segment_is_refused() {
        assert!(check_range(&segments(), UZERO, 0x1000, false).is_err());
        assert!(check_range(&segments(), 0x1_0800, 0x1000, false).is_err());
        assert!(check_range(&segments(), 0x1_3000, 0x100, false).is_err());
        assert!(check_range(&segments(), 0x1_0800, 0x2800, false).is_err());
    }

    /// A range that starts below [`UZERO`] is refused though a segment holds it,
    /// at null above all.
    #[test]
    fn range_below_user_memory_is_refused() {
        let mut segs = Segments::new();
        segs.push(Segment::new(Kind::Data, 0, 2 * UZERO, Perms::of(Kind::Data))).unwrap();
        for write in [false, true] {
            assert!(check_range(&segs, 0, 1, write).is_err());
            assert!(check_range(&segs, UZERO - 1, 2, write).is_err());
            assert!(check_range(&segs, UZERO, 1, write).is_ok());
        }
    }
}
