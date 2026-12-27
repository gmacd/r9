//! The device side of the tree: the [`Dev`] trait every device
//! implements, the static device table by letter, and the walk, open,
//! read and write the Chan path runs through.  Every operation of the
//! trait defaults to failing with a fixed string, so a device implements
//! only what it serves.
//!
//! The walk asks the device that serves the directory it is in, and the
//! device is served the directory's Chan as well as the element, so a
//! device with more than one directory can tell them apart.  The stat
//! and directory reads deal in 9P2000 stat records, the [`ninep`] crate's
//! [`Stat`](ninep::Stat) and its encode and decode: a device writes one
//! record with [`stat`](Dev::stat), and a read of a directory's Chan
//! returns whole records.

use crate::chan::{Chan, Qid};

/// The most bytes a path holds: the limit the open path enforces.
pub const PATH_MAX: usize = 256;

/// The error string for a path that is not absolute or holds a `..`.
pub const ERR_BADPATH: &str = "bad path";

/// The error string for an attach spec the device does not know.
pub const ERR_BADSPEC: &str = "bad attach specifier";

/// The error string for a name the directory does not hold.
pub const ERR_NOENT: &str = "file does not exist";

/// The error string for a walk into something that is not a directory.
pub const ERR_NOTDIR: &str = "not a directory";

/// The error string for a descriptor that names no open file.
pub const ERR_BADFD: &str = "bad file descriptor";

/// The error string for a read or write the open mode does not allow.
pub const ERR_BADUSE: &str = "file not open for that";

/// The error string for an argument a call does not accept.
pub const ERR_BADARG: &str = "bad argument";

/// The error string for a user address the checked copy refuses.
pub const ERR_BADADDR: &str = "bad address";

/// The error string for a call the kernel has no memory to serve.
pub const ERR_NOMEM: &str = "out of memory";

/// The error string for an operation the device does not serve.
pub const ERR_UNSUPPORTED: &str = "unsupported";

/// The owner's name a device gives its files, until there are users.
pub const OWNER: &str = "r9";

/// A device: the files it serves in its own tree.  Every operation
/// defaults to failing, so a device implements only what it serves.
pub trait Dev: Sync {
    /// The qid of the device's root, where the walk of a `#` name starts.
    /// `spec` is what the name holds between the device letter and its
    /// first `/`, and its meaning is the device's own.  The default refuses,
    /// for a device with no root to walk.
    fn attach(&self, _spec: &[u8]) -> crate::Result<Qid> {
        Err(ERR_UNSUPPORTED)
    }

    /// The qid of the child `elem` of the directory `dir`, or an error
    /// when the device holds no such child: the device is served the
    /// directory's Chan as well as the element, so a device with more
    /// than one directory can tell them apart.
    fn walk(&self, _dir: &Chan, _elem: &[u8]) -> crate::Result<Qid> {
        Err(ERR_NOENT)
    }

    /// Write the 9P2000 stat record of `chan` into `buf`, returning its
    /// length, or an error when the device does not serve the stat or
    /// the buffer is too small to hold the record.
    fn stat(&self, _chan: &Chan, _buf: &mut [u8]) -> crate::Result<usize> {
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
    /// read at and never reads the Chan's own.  A read of a directory's
    /// Chan returns whole stat records, as many as fit, the offset
    /// counting the bytes of records returned so far; a buffer too
    /// small for the next record is an error when nothing fits.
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

    /// Set the stat of `chan` from the 9P2000 record in `buf`: not
    /// served yet.
    fn wstat(&self, _chan: &Chan, _buf: &[u8]) -> crate::Result<()> {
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
    Device { letter: b'|', dev: &crate::devpipe::Pipes },
    #[cfg(test)]
    Device { letter: b't', dev: &crate::chan::tests::Counting },
];

/// The index of the root device in [`DEVICES`].
pub const ROOT: usize = 0;

/// The index of the console device in [`DEVICES`].
pub const CONSOLE: usize = 1;

/// The index of the pipe device in [`DEVICES`].
pub const PIPE: usize = 2;

/// The index of the test device in [`DEVICES`].
#[cfg(test)]
pub const COUNTING: usize = 3;

/// The qid of the child `elem` of the directory `dir`, or an error when
/// the device holds no such child.
pub fn walk(dev: usize, dir: &Chan, elem: &[u8]) -> crate::Result<Qid> {
    DEVICES[dev].dev.walk(dir, elem)
}

/// The qid of the root of the device `dev`, attached with `spec`.
pub fn attach(dev: usize, spec: &[u8]) -> crate::Result<Qid> {
    DEVICES[dev].dev.attach(spec)
}

/// Write the 9P2000 stat record of `chan` into `buf`, asking its device.
pub fn stat(chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
    DEVICES[chan.dev()].dev.stat(chan, buf)
}

/// Write the 9P2000 stat record of `chan` into `buf` with `name` in place of
/// the name its device gives it: the file at a mount point is known by the
/// path that reached it.
pub fn stat_as(chan: &Chan, name: &[u8], buf: &mut [u8]) -> crate::Result<usize> {
    let name = core::str::from_utf8(name).map_err(|_| ERR_BADPATH)?;
    let mut record = [0u8; RECORD_MAX];
    let n = stat(chan, &mut record)?;
    ninep::Stat { name, ..ninep::Stat::decode(&record[..n])? }.encode(buf)
}

/// Open the file `chan` names with `mode`, asking its device, and keep the
/// mode in the Chan.  The device is not shown
/// [`OCEXEC`](crate::syscall::OCEXEC), which is about the descriptor and not
/// the file.
pub fn open(chan: &Chan, mode: u64) -> crate::Result<()> {
    DEVICES[chan.dev()].dev.open(chan, mode & !crate::syscall::OCEXEC)?;
    chan.set_mode(mode);
    Ok(())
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

/// The stat record of the file `name` on device `dev` with qid `qid`:
/// the record every file of the spike carries — the qid, the name, the
/// owner [`OWNER`], no times and no length, and the directory bit in the
/// mode when the qid says directory.  Devices encode it with
/// [`Stat::encode`](ninep::Stat::encode), and a directory read hands
/// its children to [`read_records`].
pub fn record_of<'a>(dev: usize, qid: Qid, name: &'a str) -> ninep::Stat<'a> {
    record_with_len(dev, qid, name, 0)
}

/// The stat record of the file `name` on device `dev` with qid `qid`
/// and the byte length `length`, as [`record_of`] is but with the
/// length a device's files carry in it.
pub fn record_with_len<'a>(dev: usize, qid: Qid, name: &'a str, length: u64) -> ninep::Stat<'a> {
    ninep::Stat {
        ty: qid.ty,
        dev: dev as u32,
        qid,
        mode: if qid.is_dir() { ninep::DMDIR } else { 0 },
        atime: 0,
        mtime: 0,
        length,
        name,
        uid: OWNER,
        gid: OWNER,
        muid: OWNER,
    }
}

/// The most bytes a stat record holds: the header's bytes plus four
/// strings of [`NAME_LEN`](crate::chan::NAME_LEN) bytes each with their
/// terminators — the bound the directory read's scratch buffer holds.
pub(crate) const RECORD_MAX: usize = ninep::HEADER_LEN + 4 * (crate::chan::NAME_LEN + 1);

/// Write the stat records of the directory's children into `buf`,
/// returning the bytes written: whole records, as many as fit, the
/// offset counting the bytes of the records before it.  A buffer too
/// small for the first record is an error; one too small for the next
/// record ends the read, and a read at or past the last record is the
/// end of the directory.
pub fn read_records(
    dev: usize,
    offset: u64,
    buf: &mut [u8],
    children: &[(Qid, &str)],
) -> crate::Result<usize> {
    read_records_with_len(dev, offset, buf, children.iter().map(|&(qid, name)| (qid, name, 0)))
}

/// [`read_records`] over children that carry their length: each child
/// is a qid, a name and the file's byte length, and the records are
/// written with [`record_with_len`].
pub fn read_records_with_len<'a>(
    dev: usize,
    offset: u64,
    buf: &mut [u8],
    children: impl Iterator<Item = (Qid, &'a str, u64)>,
) -> crate::Result<usize> {
    let mut written = 0;
    let mut before = 0u64;
    for (qid, name, length) in children {
        let mut scratch = [0u8; RECORD_MAX];
        let n = record_with_len(dev, qid, name, length).encode(&mut scratch)?;
        if before + n as u64 <= offset {
            before += n as u64;
            continue;
        }
        if written + n > buf.len() {
            if written == 0 {
                return Err(ninep::ERR_SHORT);
            }
            break;
        }
        buf[written..written + n].copy_from_slice(&scratch[..n]);
        written += n;
        before += n as u64;
    }
    Ok(written)
}

/// The open a directory's device serves: reading, which lists the
/// directory's stat records, and nothing that writes — a directory holds
/// records, not bytes, so a mode that writes fails.
pub fn open_directory(mode: u64) -> crate::Result<()> {
    if mode & (crate::syscall::OWRITE | crate::syscall::ORDWR) != 0 {
        Err(ERR_BADARG)
    } else {
        Ok(())
    }
}
