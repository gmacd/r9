//! The device side of the tree: the [`Dev`] trait every device
//! implements, the static device table by letter, and the walk, open,
//! read and write the Chan path runs through.  Every operation of the
//! trait defaults to failing with a fixed string, so a device implements
//! only what it serves.

use crate::chan::{Chan, Qid};

/// The most bytes a path holds: the limit the open path enforces.
pub const PATH_MAX: usize = 256;

/// The error string for a path that is not absolute or holds a `..`.
pub const ERR_BADPATH: &str = "bad path";

/// The error string for a name the directory does not hold.
pub const ERR_NOENT: &str = "file does not exist";

/// The error string for a walk into something that is not a directory.
pub const ERR_NOTDIR: &str = "not a directory";

/// The error string for a descriptor that names no open file.
pub const ERR_BADFD: &str = "bad file descriptor";

/// The error string for an argument a call does not accept.
pub const ERR_BADARG: &str = "bad argument";

/// The error string for a user address the checked copy refuses.
pub const ERR_BADADDR: &str = "bad address";

/// The error string for an operation the device does not serve.
pub const ERR_UNSUPPORTED: &str = "unsupported";

/// The stat of a file: its type and its length in bytes.
pub struct Stat {
    /// The type of the file, with the directory bit for a directory.
    pub ty: u8,
    /// The length of the file in bytes.
    pub length: u64,
}

/// A device: the files it serves in its own tree.  Every operation
/// defaults to failing, so a device implements only what it serves.
pub trait Dev: Sync {
    /// Attach the device at `path`: not served yet.
    fn attach(&self, _path: &[u8]) -> crate::Result<()> {
        Err(ERR_UNSUPPORTED)
    }

    /// The qid of the child `elem` of one of the device's directories,
    /// or an error when the device holds no such child.
    fn walk(&self, _elem: &[u8]) -> crate::Result<Qid> {
        Err(ERR_NOENT)
    }

    /// The stat of `chan`: not served yet.
    fn stat(&self, _chan: &Chan) -> crate::Result<Stat> {
        Err(ERR_UNSUPPORTED)
    }

    /// Open `chan` with `mode`.
    fn open(&self, _chan: &Chan, _mode: u64) -> crate::Result<()> {
        Err(ERR_UNSUPPORTED)
    }

    /// Create `chan` with `mode`: not served yet.
    fn create(&self, _chan: &Chan, _mode: u64) -> crate::Result<Qid> {
        Err(ERR_UNSUPPORTED)
    }

    /// Close `chan`.  The default does nothing and succeeds: a device
    /// with no close action serves every Chan it opens, and no device
    /// fails a close, so the last reference to a Chan can run its
    /// device's close as it drops.
    fn close(&self, _chan: &Chan) -> crate::Result<()> {
        Ok(())
    }

    /// Read up to `buf.len()` bytes from `chan` at `offset` into `buf`,
    /// returning the number read; zero is the end of the file.  The
    /// syscall picks the offset: the Chan's own when the call asked for
    /// -1, the caller's otherwise.  A device is served the offset to
    /// read at and never reads the Chan's own.
    fn read(&self, _chan: &Chan, _offset: u64, _buf: &mut [u8]) -> crate::Result<usize> {
        Err(ERR_UNSUPPORTED)
    }

    /// Write `buf` to `chan` at `offset`, returning the number written.
    /// The syscall picks the offset as [`Dev::read`] says, and a device
    /// never reads the Chan's own.
    fn write(&self, _chan: &Chan, _offset: u64, _buf: &[u8]) -> crate::Result<usize> {
        Err(ERR_UNSUPPORTED)
    }

    /// Remove `chan`: not served yet.
    fn remove(&self, _chan: &Chan) -> crate::Result<()> {
        Err(ERR_UNSUPPORTED)
    }

    /// Set the stat of `chan`: not served yet.
    fn wstat(&self, _chan: &Chan, _stat: &Stat) -> crate::Result<()> {
        Err(ERR_UNSUPPORTED)
    }
}

/// One device in the table: the letter it goes by and the device.
pub struct Device {
    /// The letter the device goes by, as in `#c`.
    pub letter: u8,
    /// The device itself.
    pub dev: &'static dyn Dev,
}

/// The device table, by the letter the device goes by: `r` is the root
/// and `c` is the console.  A Chan names its device by its index here.
/// The test build holds one more device, `t`, whose close the test of
/// the Chan's drop counts.
pub static DEVICES: &[Device] = &[
    Device { letter: b'r', dev: &crate::devroot::Devroot },
    Device { letter: b'c', dev: &crate::cons::Console },
    #[cfg(test)]
    Device { letter: b't', dev: &crate::chan::tests::Counting },
];

/// The index of the root device in [`DEVICES`].
pub const ROOT: usize = 0;

/// The index of the console device in [`DEVICES`].
pub const CONSOLE: usize = 1;

/// The index of the test device in [`DEVICES`].
#[cfg(test)]
pub const COUNTING: usize = 2;

/// The qid of the child `elem` of the device `dev`, or an error when
/// the device holds no such child.
pub fn walk(dev: usize, elem: &[u8]) -> crate::Result<Qid> {
    DEVICES[dev].dev.walk(elem)
}

/// Open the file `chan` names with `mode`, asking its device.
pub fn open(chan: &Chan, mode: u64) -> crate::Result<()> {
    DEVICES[chan.dev()].dev.open(chan, mode)
}

/// Close the file `chan` names, asking its device.
pub fn close(chan: &Chan) -> crate::Result<()> {
    DEVICES[chan.dev()].dev.close(chan)
}

/// Read up to `buf.len()` bytes from the file `chan` names at `offset`
/// into `buf`, asking its device.
pub fn read(chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    DEVICES[chan.dev()].dev.read(chan, offset, buf)
}

/// Write `buf` to the file `chan` names at `offset`, asking its device.
pub fn write(chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
    DEVICES[chan.dev()].dev.write(chan, offset, buf)
}
