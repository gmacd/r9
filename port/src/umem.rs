//! The checked user memory access: the only way the kernel reads and
//! writes a user process's memory.  The copies validate the whole range
//! against the calling process's segments and their permissions before
//! touching it.  A range that wraps, falls outside the segments or starts
//! below [`UZERO`] is refused, so no copy has a null user address.
//!
//! The access itself is a copy that stops at a fault, while the process's address space is
//! loaded, as the machine's trap path keeps it for a system call.  The caller must therefore run
//! with that loaded.  The machine checks the access as one of the program's.  So a page that is
//! gone since the range was checked gives [`ERR_BADADDR`], as one that never was there does.  One that
//! is only gone for a moment, while it is moved for a neighbour in the same space, is waited for.
//!
//! A page that a fork left in several spaces is read-only until one of them writes it.
//! The kernel does not wait for the fault: it has each page of the range be the process's
//! own before it writes the first byte.  One that is shared again by the time of the write
//! faults, and is made the process's own then.

use crate::arch::{self, Owned};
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
    read_in(user_addr, dst)
}

/// Fill `dst` from `user_addr`, once the range is checked.
fn read_in(user_addr: usize, dst: &mut [u8]) -> crate::Result<()> {
    let mut done = 0;
    while done < dst.len() {
        let copied = arch::user_copy_in(user_addr + done, &mut dst[done..]);
        done += copied.done;
        if done < dst.len() && !arch::is_user_page(copied.fault) {
            return Err(ERR_BADADDR);
        }
    }
    Ok(())
}

/// Read the word at `user_addr`, a multiple of 4 in a segment of the calling process, in one
/// access, or give the address of the fault.  This neither sleeps nor takes a lock.
pub(crate) fn read_word(user_addr: usize) -> Result<u32, usize> {
    #[cfg(test)]
    assert_own_space();
    let mut word = [0; 4];
    let copied = arch::user_copy_in(user_addr, &mut word);
    if copied.done == word.len() { Ok(u32::from_ne_bytes(word)) } else { Err(copied.fault) }
}

/// Copy `src` into user memory at `user_addr`: the whole range is checked
/// against the calling process's segments and their write permission
/// before the first byte is written, so a write to a text segment is
/// refused.  A range that wraps or falls outside the segments is refused.  Fails as
/// [`check_writable`] does, with nothing written unless the memory changed after the check.
pub fn copy_out(user_addr: usize, src: &[u8]) -> crate::Result<()> {
    check_writable(user_addr, src.len())?;
    write_out(user_addr, src)
}

/// Write `src` to `user_addr`, once the range is checked.
fn write_out(user_addr: usize, src: &[u8]) -> crate::Result<()> {
    let mut done = 0;
    while done < src.len() {
        let copied = arch::user_copy_out(user_addr + done, &src[done..]);
        done += copied.done;
        if done < src.len() {
            own_page(copied.fault)?;
        }
    }
    Ok(())
}

/// Have the page at `addr` be the calling process's own, to be written.
fn own_page(addr: usize) -> crate::Result<()> {
    match proc::own_page(addr) {
        Owned::Yes => Ok(()),
        Owned::NotWritable => Err(ERR_BADADDR),
        Owned::NoMemory => Err(ERR_NOMEM),
    }
}

/// Check that `[user_addr, user_addr + len)` is user memory the calling
/// process may write: the range does not wrap, every address of it lies in
/// one of the caller's segments, and every segment it touches allows
/// writes.  A zero length touches no address and passes wherever it sits.
/// A range that fails gives [`ERR_BADADDR`].
///
/// The pages of the range that other spaces have too are copied, which gives
/// [`ERR_NOMEM`] when there is no memory for that.  So once this has passed, a copy-out to the range
/// in the same system call does not fail, however long the call sleeps in between, unless another
/// process has the same memory.  That one can fork, which has the pages copied once more, or unmap
/// them.  Then the copy-out can fail, and with it the call, though what it read is gone.
/// What the program sees in its memory does not change.
pub fn check_writable(user_addr: usize, len: usize) -> crate::Result<()> {
    check_current(user_addr, len, true).map_err(|_| ERR_BADADDR)?;
    let first = user_addr - user_addr % PAGE_SIZE_4K;
    (first..user_addr + len).step_by(PAGE_SIZE_4K).filter(|_| len > 0).try_for_each(own_page)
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
    use std::vec::Vec;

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

    /// A copy whose page is gone by the time of the access gives [`ERR_BADADDR`], and one that was
    /// moved or shared again is made after all, or fails when there is no memory.
    #[test]
    fn a_fault_of_a_copy_is_no_panic() {
        use crate::arch::test_fault;
        let source: Vec<u8> = (0..200).collect();
        let mut memory = [0; 200];
        let at = memory.as_mut_ptr().addr();
        let mut read = [0; 200];
        for (owned, result) in [
            (Owned::Yes, Ok(())),
            (Owned::NotWritable, Err(ERR_BADADDR)),
            (Owned::NoMemory, Err(ERR_NOMEM)),
        ] {
            test_fault(at + 100, 3, owned);
            assert_eq!(write_out(at, &source), result);
        }
        for (owned, result) in [(Owned::Yes, Ok(())), (Owned::NotWritable, Err(ERR_BADADDR))] {
            test_fault(at + 100, 3, owned);
            read.fill(0);
            assert_eq!(read_in(at, &mut read), result);
            assert_eq!(read[..] == source, result.is_ok());
        }
        test_fault(0, 0, Owned::Yes);
        assert_eq!(read_in(at, &mut read), Ok(()));
        assert_eq!(read[..], source);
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
