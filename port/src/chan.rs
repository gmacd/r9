//! Chan: an open file or a place in a tree — which device, the device's
//! identity for the file, an offset, the open mode, a device-private
//! `u64`, and the name it was reached by.  A Chan is shared by reference
//! count as an `Arc<Chan>`: the parts that never change after the Chan is
//! made are plain fields, and the mutable parts — the offset, the open
//! mode and the device-private word — sit behind a lock, so a Chan shared
//! between processes keeps one offset and one private word.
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

/// The most bytes a Chan's name holds, not counting the terminator.
pub const NAME_LEN: usize = 256;

/// The bit of a [`Qid`]'s type that marks a directory.
pub const QTDIR: u8 = 1 << 7;

/// The identity of a file a device gives: the device's path number for
/// the file, a version that changes when the file changes, and a type
/// with [`QTDIR`] for a directory.  The path number is the device's own:
/// two devices may give the same number to two different files.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Qid {
    /// The device's path number for the file.
    pub path: u64,
    /// The version of the file, which changes when the file changes.
    pub version: u32,
    /// The type of the file, with [`QTDIR`] for a directory.
    pub ty: u8,
}

impl Qid {
    /// Whether the qid names a directory.
    pub fn is_dir(&self) -> bool {
        self.ty & QTDIR != 0
    }
}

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
/// the name it was reached by, and its mutable state behind a lock.  The
/// device index is an index into the device table in [`crate::dev`], and
/// the device serves the Chan's reads and writes.
pub struct Chan {
    dev: usize,
    qid: Qid,
    name: [u8; NAME_LEN],
    name_len: usize,
    state: IrqLock<State>,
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

    /// The Chan's own offset, for the syscalls that pick where a read or
    /// write goes and for [`seek`](crate::syscall) to move.  A device is
    /// served the offset to read at and never reads the Chan's own.  The
    /// syscalls are the only callers: crate-wide visibility is as close
    /// as the module tree allows, since they are siblings of this module.
    pub(crate) fn offset(&self) -> u64 {
        self.state.with(|state| state.offset)
    }

    /// Set the Chan's own offset, for the seek syscall: only the seek
    /// moves it, and an explicit read or write offset never touches it.
    pub(crate) fn set_offset(&self, offset: u64) {
        self.state.with(|state| state.offset = offset);
    }

    /// Advance the Chan's own offset by `n` bytes, for the read and write
    /// syscalls after the device has returned the count it moved.
    pub(crate) fn advance(&self, n: u64) {
        self.state.with(|state| state.offset += n);
    }

    /// The mode the Chan was opened with.
    pub fn mode(&self) -> u64 {
        self.state.with(|state| state.mode)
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
    use core::sync::atomic::{AtomicUsize, Ordering};

    use alloc::sync::Arc;

    use super::{Chan, Qid};
    use crate::dev::{self, Dev};

    static CLOSES: AtomicUsize = AtomicUsize::new(0);

    /// The number of closes the counting device has run so far.
    pub(crate) fn closes() -> usize {
        CLOSES.load(Ordering::Relaxed)
    }

    /// A device that counts the closes it runs and never fails one.
    pub struct Counting;

    impl Dev for Counting {
        fn close(&self, _chan: &Chan) -> crate::Result<()> {
            CLOSES.fetch_add(1, Ordering::Relaxed);
            Ok(())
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
}
