//! Chan: an open file or a place in a tree — which device, the device's
//! identity for the file, an offset, the open mode, a device-private
//! `u64`, and the name it was reached by.  A Chan is shared by reference
//! count as an `Arc<Chan>`: the parts that never change after the Chan is
//! made are plain fields, and the mutable parts — the offset, the open
//! mode and the device-private word — sit behind a lock, so a Chan shared
//! between processes keeps one offset and one private word.
//!
//! Processes that share a Chan share its offset.  A write at the Chan's own
//! offset reserves its range before it calls the device, so two writers get
//! ranges of their own, and a seek moves the offset in one step.  Reads at
//! the Chan's own offset take turns on a sleeping lock held across the
//! device call, so two readers never get the same bytes, and a directory's
//! offset stays at the start of a record.  A write does not wait for that
//! lock: a read can sleep until input arrives, and must not hold off a write
//! to the same Chan.
//!
//! The last reference to a Chan runs its device's close as it drops, and
//! a close may sleep — a 9P clunk will — so the last reference must be
//! dropped in process context with no lock held and interrupts enabled.
//! The paths that take Chans out of a descriptor group — the close call
//! and the end of a process — take them out under the lock and drop them
//! after releasing it, and [`FdGroup`](crate::fd::FdGroup) takes its
//! Chans out under the lock for its own drop.

use alloc::sync::Arc;

use crate::mcslock::IrqLock;
use crate::qlock::QLock;

/// The identity of a file a device gives, [`Qid`], and the bit of its
/// type that marks a directory, [`QTDIR`]: the one definition lives in
/// the 9P crate, which the stat records and the Chans share.
pub use ninep::{QTDIR, Qid};

/// The most bytes a Chan's name holds, not counting the terminator.
pub const NAME_LEN: usize = 256;

/// The parts of a Chan that change while it is open: the offset reads and
/// writes go to, the mode it was opened with, and the device-private word
/// the device keeps for the Chan.
#[derive(Clone, Copy)]
struct State {
    offset: u64,
    mode: u64,
    private: u64,
}

/// An open file: the device that serves it, the device's identity for it,
/// the name it was reached by, its mutable state behind a lock, and the
/// sleeping lock the reads at the Chan's own offset take turns on.  The
/// device index is an index into the device table in [`crate::dev`], and
/// the device serves the Chan's reads and writes.  The sleeping lock covers
/// the reads at the Chan's own offset and a directory's seeks; a write at the
/// Chan's own offset reserves its range under the state lock instead.
pub struct Chan {
    dev: usize,
    qid: Qid,
    name: [u8; NAME_LEN],
    name_len: usize,
    state: IrqLock<State>,
    reading: QLock<()>,
}

impl Chan {
    /// A Chan of device `dev` for the file `qid`, reached by `name`,
    /// opened with `mode`.  The name is truncated to [`NAME_LEN`] bytes.
    pub fn new(dev: usize, qid: Qid, name: &[u8], mode: u64) -> Arc<Chan> {
        let name_len = name.len().min(NAME_LEN);
        let mut buf = [0u8; NAME_LEN];
        buf[..name_len].copy_from_slice(&name[..name_len]);
        Arc::new(Chan {
            dev,
            qid,
            name: buf,
            name_len,
            state: IrqLock::new("chan", State { offset: 0, mode, private: 0 }),
            reading: QLock::new(()),
        })
    }

    /// The index of the device that serves the Chan.
    pub fn dev(&self) -> usize {
        self.dev
    }

    /// The device's identity for the file.
    pub fn qid(&self) -> Qid {
        self.qid
    }

    /// The name the Chan was reached by.
    pub fn name(&self) -> &[u8] {
        &self.name[..self.name_len]
    }

    /// The Chan's own offset.  A device is served the offset to read at and
    /// never reads the Chan's own.
    pub(crate) fn offset(&self) -> u64 {
        self.state.with(|state| state.offset)
    }

    /// Read into `buf` at the Chan's own offset and advance it by the number
    /// of bytes the device returned, one reader at a time.  This may sleep.
    pub(crate) fn read_next(&self, buf: &mut [u8]) -> crate::Result<usize> {
        self.reading.with(|_| {
            let n = crate::dev::read(self, self.offset(), buf)?;
            self.state.with(|state| state.offset = state.offset.saturating_add(n as u64));
            Ok(n)
        })
    }

    /// Write `buf` at the Chan's own offset.  The range is reserved in one
    /// hold of the state lock before the device is called, so a second
    /// writer goes after this one, and what the device did not write is
    /// given back.
    pub(crate) fn write_next(&self, buf: &[u8]) -> crate::Result<usize> {
        let len = buf.len() as u64;
        let at = self.state.with(|state| {
            let at = state.offset;
            state.offset = at.saturating_add(len);
            at
        });
        let result = crate::dev::write(self, at, buf);
        let short = len.saturating_sub(*result.as_ref().unwrap_or(&0) as u64);
        if short > 0 {
            self.state.with(|state| state.offset = state.offset.saturating_sub(short));
        }
        result
    }

    /// Move the Chan's own offset to what `to` gives for the current one, in
    /// one hold of the state lock, and return the new offset; an error from
    /// `to` leaves the offset where it was.  On a directory the move waits
    /// its turn with the reads, so it cannot land in the middle of one and
    /// leave the offset inside a record.  `to` must not sleep.
    pub(crate) fn seek(&self, to: impl Fn(u64) -> crate::Result<u64>) -> crate::Result<u64> {
        let step = || {
            self.state.with(|state| {
                state.offset = to(state.offset)?;
                Ok(state.offset)
            })
        };
        if self.qid.is_dir() { self.reading.with(|_| step()) } else { step() }
    }

    /// The mode the Chan was opened with.
    pub fn mode(&self) -> u64 {
        self.state.with(|state| state.mode)
    }

    /// Set the mode the Chan is open with.
    pub(crate) fn set_mode(&self, mode: u64) {
        self.state.with(|state| state.mode = mode);
    }

    /// The device-private word.
    pub fn private(&self) -> u64 {
        self.state.with(|state| state.private)
    }

    /// Set the device-private word.
    pub fn set_private(&self, private: u64) {
        self.state.with(|state| state.private = private);
    }
}

/// The last reference to a Chan runs its device's close as it drops.  No
/// device fails a close and the default does nothing, so the result has
/// nowhere to go; the drop must happen with no lock held and interrupts
/// enabled, because a close may sleep.
impl Drop for Chan {
    fn drop(&mut self) {
        let _ = crate::dev::close(self);
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

    use alloc::sync::Arc;

    use super::{Chan, Qid};
    use crate::dev::{self, Dev};

    static CLOSES: AtomicUsize = AtomicUsize::new(0);

    static MASKED_CLOSES: AtomicUsize = AtomicUsize::new(0);

    /// The offset of the last write the counting device took.
    static WRITTEN_AT: AtomicU64 = AtomicU64::new(0);

    /// The most bytes one write of the counting device takes.
    const WRITE_MAX: usize = 10;

    /// The number of closes the counting device has run so far.
    pub(crate) fn closes() -> usize {
        CLOSES.load(Ordering::Relaxed)
    }

    /// The number of those closes that ran with interrupts masked, as they
    /// are while an `IrqLock` is held.
    pub(crate) fn masked_closes() -> usize {
        MASKED_CLOSES.load(Ordering::Relaxed)
    }

    /// A device that counts the closes it runs and never fails one, takes at
    /// most [`WRITE_MAX`] bytes of a write, and refuses one that starts with
    /// `!`.
    pub struct Counting;

    impl Dev for Counting {
        fn close(&self, _chan: &Chan) -> crate::Result<()> {
            CLOSES.fetch_add(1, Ordering::Relaxed);
            if !crate::arch::islo() {
                MASKED_CLOSES.fetch_add(1, Ordering::Relaxed);
            }
            Ok(())
        }

        fn write(&self, _chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
            if buf.first() == Some(&b'!') {
                return Err(dev::ERR_BADARG);
            }
            WRITTEN_AT.store(offset, Ordering::Relaxed);
            Ok(buf.len().min(WRITE_MAX))
        }
    }

    /// The device's close runs when the last of several references to the
    /// Chan drops, and runs exactly once: the references that are not the
    /// last drop without closing, and only the last one closes.  The
    /// process-table lock keeps the test apart from the other test that
    /// counts the device's closes.
    #[test]
    fn last_reference_closes_the_device_once() {
        let _lock = crate::proc::lock_for_test();
        let before = closes();
        let chan = Chan::new(dev::COUNTING, Qid { path: 1, version: 0, ty: 0 }, b"counted", 0);
        let second = Arc::clone(&chan);
        let third = Arc::clone(&chan);
        assert_eq!(closes(), before);
        drop(second);
        drop(third);
        assert_eq!(closes(), before);
        drop(chan);
        assert_eq!(closes(), before + 1);
    }

    /// A write at the Chan's own offset goes where the last one ended: the
    /// offset advances by what the device took, whether that is all of the
    /// buffer, part of it, or none of it.  A seek sees the same offset, and
    /// one that fails leaves it alone.
    #[test]
    fn writes_and_seeks_move_the_offset() {
        let _lock = crate::proc::lock_for_test();
        let chan = Chan::new(dev::COUNTING, Qid { path: 1, version: 0, ty: 0 }, b"counted", 0);

        assert_eq!(chan.write_next(b"abcd"), Ok(4));
        assert_eq!((WRITTEN_AT.load(Ordering::Relaxed), chan.offset()), (0, 4));
        assert_eq!(chan.write_next(&[b'x'; 30]), Ok(WRITE_MAX));
        assert_eq!((WRITTEN_AT.load(Ordering::Relaxed), chan.offset()), (4, 14));
        assert!(chan.write_next(b"!no").is_err());
        assert_eq!(chan.offset(), 14);

        assert_eq!(chan.seek(|at| Ok(at + 6)), Ok(20));
        assert!(chan.seek(|_| Err(dev::ERR_BADARG)).is_err());
        assert_eq!(chan.offset(), 20);
    }
}
