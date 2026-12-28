//! The disk device `#S`, in outline Plan 9's sd: a directory for each disk, `sd0` and so
//! on, with two files.
//!
//! - `data` is the disk's bytes.  It is read and written at any offset and length, and
//!   its length is the disk's.  A read past the end gives nothing and a write there fails;
//!   one that crosses the end stops at it.  It is open for writing once at a time, so that
//!   two file servers can't have one disk.  The copies of that descriptor all write.
//! - `ctl` reads as `geometry 32768 512`, the number of sectors and the bytes of one.  A
//!   write of `flush` returns when all that was written before is on the disk for good.
//!
//! A driver gives the device each disk it finds, up to [`NDISKS`], with
//! [`Disks::register`].
//!
//! A read or write goes to the driver in pieces of at most [`PIECE`] bytes that end at a sector.
//! A piece that covers only a part of a sector is written by reading that sector first.
//! The writers of a disk take turns, each for all of its write, so neither can put back
//! what a sector held before the other wrote it.  Of two writes, all of one is on the disk
//! after all of the other.  A read takes no turn, so it may find some of the sectors of a
//! write and not the rest.  All this is of one call to the device, which is of
//! [`IOUNIT`](crate::syscall::IOUNIT) bytes at most.
//!
//! What is waited for before anything was done, the turn or the driver's room for a
//! request, can be interrupted.  A read or write that fails after its first piece gives
//! the count of what was done.

use core::cmp::min;

use alloc::sync::Arc;

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{
    self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, ERR_NOMEM, ERR_PERM, ERR_UNSUPPORTED, Text,
};
use crate::devfb::ERR_INUSE;
use crate::mcslock::IrqLock;
use crate::once::Once;
use crate::qlock::QLock;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The error string for a write, or a driver's request, past the end of a disk.
pub const ERR_PAST_END: &str = "past the end of the disk";

/// The most disks there are.
pub const NDISKS: usize = 4;

/// The most bytes a driver is asked to move at once, which is also the largest sector.
pub const PIECE: usize = 4096;

/// What a disk is like.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Geometry {
    pub sectors: u64,

    /// The bytes of a sector: a power of two that is no more than [`PIECE`].
    pub sector_size: usize,
    pub is_read_only: bool,
}

impl Geometry {
    /// The bytes of the disk.
    fn len(&self) -> u64 {
        self.sectors * self.sector_size as u64
    }

    /// Fail unless `len` bytes from the start of `sector` are whole sectors of the disk, of one
    /// [`PIECE`] at most.
    pub fn check(&self, sector: u64, len: usize) -> crate::Result<()> {
        if len > PIECE || !len.is_multiple_of(self.sector_size) {
            return Err(ERR_BADARG);
        }
        let count = (len / self.sector_size) as u64;
        let is_inside = sector.checked_add(count).is_some_and(|end| end <= self.sectors);
        if is_inside { Ok(()) } else { Err(ERR_PAST_END) }
    }
}

/// A driver's disk.  Every operation but [`geometry`](Disk::geometry) sleeps until the disk
/// has done it.  It fails as interrupted only when it has done nothing.
pub trait Disk: Sync {
    fn geometry(&self) -> Geometry;

    /// Fill `buf` with what the disk holds from `skip` bytes into `sector`.  The sectors that
    /// touches are [`PIECE`] bytes at most.
    fn read(&self, sector: u64, skip: usize, buf: &mut [u8]) -> crate::Result<()>;

    /// Write `data`, which is whole sectors and [`PIECE`] bytes at most, from `sector` on.
    fn write(&self, sector: u64, data: &[u8]) -> crate::Result<()>;

    /// Make what was written before last.
    fn flush(&self) -> crate::Result<()>;
}

/// A disk, the [`address`] of the Chan that has it open for writing, and its writers' turn,
/// which comes with room for a piece that starts or ends inside a sector.
struct Unit {
    disk: Once<&'static dyn Disk>,
    writer: IrqLock<Option<usize>>,
    writing: QLock<[u8; PIECE]>,
}

/// The disk device.
pub struct Disks([Unit; NDISKS]);

/// The machine's disks, which the device serves.
pub static DISKS: Disks = Disks::new();

/// The part of a read or write that goes to the driver at once: `len` bytes from `skip`
/// bytes into `sector`.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Piece {
    sector: u64,
    skip: usize,
    len: usize,
}

impl Piece {
    /// The first piece of `len` bytes at `offset`.
    fn first(offset: u64, len: usize, sector_size: usize) -> Piece {
        let skip = (offset % sector_size as u64) as usize;
        Piece { sector: offset / sector_size as u64, skip, len: min(len, PIECE - skip) }
    }
}

/// How many of `len` bytes at `offset` are on the disk.
fn within(geometry: &Geometry, offset: u64, len: usize) -> usize {
    usize::try_from(geometry.len().saturating_sub(offset)).unwrap_or(len).min(len)
}

/// Do `len` bytes at `offset` piece by piece.  `one` does a piece, which begins at the
/// byte it is given of the whole.  Gives how many bytes were done, or the error of the
/// first piece.
fn each_piece(
    offset: u64,
    len: usize,
    sector_size: usize,
    mut one: impl FnMut(Piece, usize) -> crate::Result<()>,
) -> crate::Result<usize> {
    let mut done = 0;
    while done < len {
        let piece = Piece::first(offset + done as u64, len - done, sector_size);
        match one(piece, done) {
            Ok(()) => done += piece.len,
            Err(_) if done > 0 => break,
            Err(err) => return Err(err),
        }
    }
    Ok(done)
}

/// Read from `disk` at `offset`, up to its end.
fn read(disk: &dyn Disk, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let geometry = disk.geometry();
    let len = within(&geometry, offset, buf.len());
    each_piece(offset, len, geometry.sector_size, |piece, at| {
        disk.read(piece.sector, piece.skip, &mut buf[at..at + piece.len])
    })
}

/// Write `data` to `disk` at `offset`, up to its end.  `room` is the writers' own.
fn write(
    disk: &dyn Disk,
    room: &mut [u8; PIECE],
    offset: u64,
    data: &[u8],
) -> crate::Result<usize> {
    let geometry = disk.geometry();
    let len = within(&geometry, offset, data.len());
    each_piece(offset, len, geometry.sector_size, |piece, at| {
        write_piece(disk, geometry.sector_size, room, piece, &data[at..at + piece.len])
    })
}

/// Write `data`, which is all of `piece`, after reading what else is in the first and the
/// last sector it touches.
fn write_piece(
    disk: &dyn Disk,
    sector_size: usize,
    room: &mut [u8; PIECE],
    piece: Piece,
    data: &[u8],
) -> crate::Result<()> {
    let Piece { sector, skip, len } = piece;
    let end = skip + len;
    let whole = end.next_multiple_of(sector_size);
    if len == whole {
        return disk.write(sector, data);
    }
    let last = whole - sector_size;
    if skip > 0 {
        disk.read(sector, 0, &mut room[..sector_size])?;
    }
    if end < whole && (last > 0 || skip == 0) {
        disk.read(sector + (last / sector_size) as u64, 0, &mut room[last..whole])?;
    }
    room[skip..end].copy_from_slice(data);
    disk.write(sector, &room[..whole])
}

/// The most bytes `ctl` reads as.
const LINE_MAX: usize = "geometry 18446744073709551615 4096\n".len();

/// The most bytes the name of a disk's directory takes.
const NAME_MAX: usize = "sd0".len();
const _: () = assert!(NDISKS <= 10);

/// What the device serves, by qid path.
#[derive(Clone, Copy, Debug, PartialEq)]
enum File {
    Root,
    /// The directory of the disk with this number.
    Disk(usize),
    Data(usize),
    Ctl(usize),
}

/// The qid paths of one disk.
const PATHS: u64 = 3;

impl File {
    fn qid(self) -> Qid {
        let (path, ty) = match self {
            File::Root => (0, QTDIR),
            File::Disk(n) => (1 + PATHS * n as u64, QTDIR),
            File::Data(n) => (2 + PATHS * n as u64, 0),
            File::Ctl(n) => (3 + PATHS * n as u64, 0),
        };
        Qid { path, version: 0, ty }
    }

    fn of(qid: Qid) -> File {
        let Some(path) = qid.path.checked_sub(1) else {
            return File::Root;
        };
        let n = (path / PATHS) as usize;
        match path % PATHS {
            0 => File::Disk(n),
            1 => File::Data(n),
            _ => File::Ctl(n),
        }
    }

    /// The files of the directory of the disk `n`.
    fn children(n: usize) -> [(File, &'static str); 2] {
        [(File::Data(n), "data"), (File::Ctl(n), "ctl")]
    }
}

/// The address that tells an open Chan from the others.
fn address(chan: &Chan) -> usize {
    core::ptr::from_ref(chan).addr()
}

/// The name of the directory of the disk `n`.
fn name(n: usize) -> Text<NAME_MAX> {
    Text::format(format_args!("sd{n}"))
}

/// The qid of the device's root.
pub fn root_qid() -> Qid {
    File::Root.qid()
}

impl Disks {
    const fn new() -> Disks {
        Disks(
            [const {
                Unit {
                    disk: Once::new(),
                    writer: IrqLock::new("disk writer", None),
                    writing: QLock::new([0; PIECE]),
                }
            }; NDISKS],
        )
    }

    /// Serve `disk`, and give its number.  Fails when there are [`NDISKS`] already.
    pub fn register(&self, disk: &'static dyn Disk) -> crate::Result<usize> {
        self.0.iter().position(|unit| unit.disk.set(disk).is_ok()).ok_or(ERR_NOMEM)
    }

    /// The disk `n` and its writers' turn.
    fn unit(&self, n: usize) -> crate::Result<(&'static dyn Disk, &QLock<[u8; PIECE]>)> {
        let unit = self.0.get(n).ok_or(ERR_NOENT)?;
        Ok((*unit.disk.get().ok_or(ERR_NOENT)?, &unit.writing))
    }

    /// Make `chan` the one that writes the disk `n`, if there is none.
    fn take(&self, n: usize, chan: &Chan) -> crate::Result<()> {
        let unit = self.0.get(n).ok_or(ERR_NOENT)?;
        unit.writer.with(|writer| match writer {
            Some(_) => Err(ERR_INUSE),
            None => {
                *writer = Some(address(chan));
                Ok(())
            }
        })
    }

    /// The numbers of the disks there are.
    fn numbers(&self) -> impl Iterator<Item = usize> {
        (0..NDISKS).filter(|&n| self.unit(n).is_ok())
    }

    fn len(&self, file: File) -> crate::Result<u64> {
        match file {
            File::Data(n) => Ok(self.unit(n)?.0.geometry().len()),
            _ => Ok(0),
        }
    }
}

impl Dev for Disks {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(ERR_BADSPEC) }
    }

    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        let found = match File::of(dir.qid()) {
            File::Root => self.numbers().find(|&n| name(n).as_bytes() == elem).map(File::Disk),
            File::Disk(n) => {
                let children = File::children(n).into_iter();
                children.clone().find(|(_, name)| name.as_bytes() == elem).map(|(file, _)| file)
            }
            _ => None,
        };
        found.map(|file| file.qid().into()).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let file = File::of(chan.qid());
        let disk;
        let name = match file {
            File::Root => core::str::from_utf8(crate::devroot::last_component(chan.name()))
                .map_err(|_| ERR_NOENT)?,
            File::Disk(n) => {
                disk = name(n);
                disk.as_ref()
            }
            File::Data(_) => "data",
            File::Ctl(_) => "ctl",
        };
        dev::record_with_len(dev::SD, chan.qid(), name, self.len(file)?).encode(buf)
    }

    fn length(&self, chan: &Chan) -> crate::Result<u64> {
        match File::of(chan.qid()) {
            file @ File::Data(_) => self.len(file),
            _ => Err(ERR_UNSUPPORTED),
        }
    }

    /// The `data` of a read-only disk only reads.
    fn perm(&self, qid: Qid) -> u32 {
        let is_read_only = |n| self.unit(n).is_ok_and(|(disk, _)| disk.geometry().is_read_only);
        match File::of(qid) {
            File::Root | File::Disk(_) => 0o555,
            File::Data(n) if is_read_only(n) => 0o440,
            File::Data(_) | File::Ctl(_) => 0o660,
        }
    }

    /// `OTRUNC` does nothing to the files, whose lengths can't change.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        let file = File::of(chan.qid());
        if let File::Root | File::Disk(_) = file {
            dev::open_directory(mode)?;
            return Ok(chan);
        }
        match mode & !OTRUNC {
            OREAD => Ok(chan),
            OWRITE | ORDWR => match file {
                File::Data(n) if self.unit(n)?.0.geometry().is_read_only => Err(ERR_PERM),
                File::Data(n) => self.take(n, &chan).map(|()| chan),
                _ => Ok(chan),
            },
            _ => Err(ERR_BADARG),
        }
    }

    /// Let another open the disk for writing when `chan` was the one that did.
    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if let File::Data(n) = File::of(chan.qid())
            && let Some(unit) = self.0.get(n)
        {
            unit.writer.with(|writer| {
                if *writer == Some(address(chan)) {
                    *writer = None;
                }
            });
        }
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        match File::of(chan.qid()) {
            File::Root => {
                let children = self.numbers().map(|n| (File::Disk(n).qid(), name(n), 0));
                dev::read_records_with_len(dev::SD, offset, buf, children)
            }
            File::Disk(n) => {
                let len = self.len(File::Data(n))?;
                let children = File::children(n).into_iter();
                let children = children
                    .map(|(file, name)| (file.qid(), name, if name == "data" { len } else { 0 }));
                dev::read_records_with_len(dev::SD, offset, buf, children)
            }
            File::Data(n) => read(self.unit(n)?.0, offset, buf),
            File::Ctl(n) => {
                let Geometry { sectors, sector_size, .. } = self.unit(n)?.0.geometry();
                let line =
                    Text::<LINE_MAX>::format(format_args!("geometry {sectors} {sector_size}\n"));
                Ok(line.read_at(offset, buf))
            }
        }
    }

    fn write(&self, chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
        match File::of(chan.qid()) {
            File::Data(n) => {
                let (disk, writing) = self.unit(n)?;
                if disk.geometry().is_read_only {
                    return Err(ERR_PERM);
                }
                if !buf.is_empty() && offset >= disk.geometry().len() {
                    return Err(ERR_PAST_END);
                }
                writing.with_interruptible(|room| write(disk, room, offset, buf))
            }
            File::Ctl(n) => {
                if buf.strip_suffix(b"\n").unwrap_or(buf) != b"flush" {
                    return Err(ERR_BADARG);
                }
                self.unit(n)?.0.flush()?;
                Ok(buf.len())
            }
            _ => Err(ERR_UNSUPPORTED),
        }
    }
}

#[cfg(test)]
mod tests;
