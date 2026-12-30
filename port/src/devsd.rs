//! The disk device `#S`, in outline Plan 9's sd: a directory for each disk, `sd0` and so
//! on, with a file for each partition and `ctl`.
//!
//! - A partition's file is its bytes.  `data` is always there and is the whole disk.  A file is
//!   read and written at any offset and length, and its length is the partition's.  A read past
//!   the end gives nothing and a write there fails; one that crosses the end stops at it.
//!   A sector is open for writing once at a time, so that two file servers can't have it: an
//!   open for writing fails while a partition that shares a sector is open for that.  The
//!   copies of that descriptor all write.
//! - `ctl` reads as `geometry 32768 512`, the number of sectors and the bytes of one, and
//!   a line `part fs 8 32768` for each partition, with its first sector and the one after its
//!   last.  A write is one message:
//!   - `flush` returns when all that was written before is on the disk for good.
//!   - `part fs 8 32768` makes a partition, which may share sectors with others.  To make one
//!     again that is there does nothing.
//!   - `delpart fs` takes one away that no process has open.
//!
//! The device does not look for a table on the disk: a program does and says it to `ctl`.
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

use disktable::{Partition, WHOLE};

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{
    self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_EXISTS, ERR_NOENT, ERR_NOMEM, ERR_PERM,
    ERR_UNSUPPORTED, Name, Owner, Text,
};
use crate::devfb::ERR_INUSE;
use crate::mcslock::IrqLock;
use crate::once::Once;
use crate::qlock::QLock;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The error string for a request that the device could not do.
pub const ERR_IO: &str = "disk i/o error";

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

/// The most partitions of a disk: `data` and those of a table.
const NPARTS: usize = 1 + disktable::COUNT_MAX;

/// The number of `data`.
const DATA: u64 = 0;

/// A partition of a disk.
#[derive(Clone, Copy)]
struct Part {
    /// Its number, which no other of the disk has had.
    id: u64,
    name: Name,
    start: u64,
    end: u64,

    /// How many Chans have it open, and the [`address`] of the one that writes.
    opens: usize,
    writer: Option<usize>,
}

impl Part {
    fn partition(&self) -> Partition<'_> {
        Partition { name: self.name.as_str(), start: self.start, end: self.end }
    }

    /// The bytes of the partition on a disk like `geometry`.
    fn len(&self, geometry: &Geometry) -> u64 {
        (self.end - self.start) * geometry.sector_size as u64
    }
}

/// The partitions of a disk.
struct Parts {
    parts: [Option<Part>; NPARTS],
    next_id: u64,
}

impl Parts {
    const NONE: Parts = Parts { parts: [None; NPARTS], next_id: DATA };

    fn iter(&self) -> impl Iterator<Item = &Part> {
        self.parts.iter().flatten()
    }

    fn get(&self, id: u64) -> crate::Result<&Part> {
        self.iter().find(|part| part.id == id).ok_or(ERR_NOENT)
    }

    fn get_mut(&mut self, id: u64) -> crate::Result<&mut Part> {
        self.parts.iter_mut().flatten().find(|part| part.id == id).ok_or(ERR_NOENT)
    }

    fn named(&self, name: &[u8]) -> Option<&Part> {
        self.iter().find(|part| part.name.as_str().as_bytes() == name)
    }

    /// Make `partition`, unless there is the same.
    fn add(&mut self, partition: Partition) -> crate::Result<()> {
        if let Some(part) = self.named(partition.name.as_bytes()) {
            return if part.partition() == partition { Ok(()) } else { Err(ERR_EXISTS) };
        }
        let Partition { name, start, end } = partition;
        let name = Name::new(name.as_bytes())?;
        let free = self.parts.iter_mut().find(|part| part.is_none()).ok_or(ERR_NOMEM)?;
        *free = Some(Part { id: self.next_id, name, start, end, opens: 0, writer: None });
        self.next_id += 1;
        Ok(())
    }

    /// Take the partition `name` away, if it is not open.
    fn remove(&mut self, name: &[u8]) -> crate::Result<()> {
        let part = self.named(name).ok_or(ERR_NOENT)?;
        if part.id == DATA {
            return Err(ERR_PERM);
        }
        if part.opens > 0 {
            return Err(ERR_INUSE);
        }
        let id = part.id;
        self.parts
            .iter_mut()
            .filter(|part| part.is_some_and(|part| part.id == id))
            .for_each(|part| *part = None);
        Ok(())
    }

    /// Note that a Chan opens the partition `id`, the one at `writer` for writing.  Fails when
    /// another writes a sector of it.
    fn open(&mut self, id: u64, writer: Option<usize>) -> crate::Result<()> {
        let opened = *self.get(id)?;
        let is_written =
            |part: &Part| part.writer.is_some() && part.partition().overlaps(&opened.partition());
        if writer.is_some() && self.iter().any(is_written) {
            return Err(ERR_INUSE);
        }
        let part = self.get_mut(id)?;
        part.opens += 1;
        part.writer = part.writer.or(writer);
        Ok(())
    }

    /// Note that the Chan at `address` no longer has the partition `id` open.
    fn close(&mut self, id: u64, address: usize) -> crate::Result<()> {
        let part = self.get_mut(id)?;
        part.opens -= 1;
        part.writer = part.writer.filter(|&writer| writer != address);
        Ok(())
    }
}

/// A disk, its partitions, and its writers' turn, which comes with room for a piece that
/// starts or ends inside a sector.
struct Unit {
    disk: Once<&'static dyn Disk>,
    parts: IrqLock<Parts>,
    writing: QLock<[u8; PIECE]>,
}

impl Unit {
    fn disk(&self) -> crate::Result<&'static dyn Disk> {
        self.disk.get().copied().ok_or(ERR_NOENT)
    }

    /// The partitions, each as it is when it comes.
    fn parts(&self) -> impl Iterator<Item = Part> {
        (0..NPARTS).filter_map(|n| self.parts.with(|parts| parts.parts[n]))
    }

    /// Copy what follows `offset` of the text of `ctl` into `buf`, and return how much that is.
    fn read_control(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        let Geometry { sectors, sector_size, .. } = self.disk()?.geometry();
        let geometry = Text::format(format_args!("geometry {sectors} {sector_size}\n"));
        let parts = self.parts().map(|part| part_line(&part.partition()));
        let (mut before, mut done) = (0, 0);
        for line in core::iter::once(geometry).chain(parts) {
            let skip = offset.saturating_add(done as u64).saturating_sub(before);
            done += line.read_at(skip, &mut buf[done..]);
            before += line.as_bytes().len() as u64;
        }
        Ok(done)
    }

    fn part(&self, id: u64) -> crate::Result<Part> {
        self.parts.with(|parts| parts.get(id).copied())
    }

    /// Where on the disk `offset` in the partition `id` is, and how many of `len` bytes there are
    /// in it.  `None` is the end or past it.
    fn place(&self, id: u64, offset: u64, len: usize) -> crate::Result<Option<(u64, usize)>> {
        let (part, geometry) = (self.part(id)?, self.disk()?.geometry());
        let left = part.len(&geometry).saturating_sub(offset);
        let start = part.start * geometry.sector_size as u64;
        let len = usize::try_from(left).unwrap_or(len).min(len);
        Ok((left > 0).then(|| (start + offset, len)))
    }

    /// Do the message `message`, written to `ctl`.
    fn control(&self, message: &[u8]) -> crate::Result<()> {
        let disk = self.disk()?;
        let message = core::str::from_utf8(message).map_err(|_| ERR_BADARG)?;
        let message = message.strip_suffix('\n').unwrap_or(message);
        let mut words = message.split_ascii_whitespace();
        match (words.next(), words.next(), words.next()) {
            (Some("flush"), None, None) => disk.flush(),
            (Some("part"), ..) => {
                let partition = Partition::parse(message, disk.geometry().sectors)?;
                self.parts.with(|parts| parts.add(partition))
            }
            (Some("delpart"), Some(name), None) => {
                self.parts.with(|parts| parts.remove(name.as_bytes()))
            }
            _ => Err(ERR_BADARG),
        }
    }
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

/// The most bytes a line of `ctl` takes, which is one of a partition.
const LINE_MAX: usize =
    "part  18446744073709551615 18446744073709551615\n".len() + disktable::NAME_MAX;

/// The most bytes the name of a disk's directory takes.
const NAME_MAX: usize = "sd0".len();
const _: () = assert!(NDISKS <= 10);

/// What the device serves, by qid path.
#[derive(Clone, Copy, Debug, PartialEq)]
enum File {
    Root,
    /// The directory of the disk with this number.
    Disk(usize),
    Ctl(usize),
    /// The partition of a disk with this number and its own.
    Part(usize, u64),
}

impl File {
    fn qid(self) -> Qid {
        let (path, ty) = match self {
            File::Root => (0, QTDIR),
            File::Disk(n) => (1 + n as u64, QTDIR),
            File::Ctl(n) => (1 + (n + NDISKS) as u64, 0),
            File::Part(n, id) => (1 + n as u64 + (2 + id) * NDISKS as u64, 0),
        };
        Qid { path, version: 0, ty }
    }

    fn of(qid: Qid) -> File {
        let Some(path) = qid.path.checked_sub(1) else {
            return File::Root;
        };
        let n = (path % NDISKS as u64) as usize;
        match path / NDISKS as u64 {
            0 => File::Disk(n),
            1 => File::Ctl(n),
            kind => File::Part(n, kind - 2),
        }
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

/// The line of `ctl` for `partition`.
fn part_line(partition: &Partition) -> Text<LINE_MAX> {
    Text::format(format_args!("{partition}\n"))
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
                    parts: IrqLock::new("disk partitions", Parts::NONE),
                    writing: QLock::new([0; PIECE]),
                }
            }; NDISKS],
        )
    }

    /// Serve `disk`, and give its number.  Fails when there are [`NDISKS`] already.
    pub fn register(&self, disk: &'static dyn Disk) -> crate::Result<usize> {
        let n = self.0.iter().position(|unit| unit.disk.set(disk).is_ok()).ok_or(ERR_NOMEM)?;
        let whole = Partition { name: WHOLE, start: 0, end: disk.geometry().sectors };
        self.0[n].parts.with(|parts| parts.add(whole))?;
        Ok(n)
    }

    /// The disk `n`, if there is one.
    fn unit(&self, n: usize) -> crate::Result<&Unit> {
        self.0.get(n).filter(|unit| unit.disk.get().is_some()).ok_or(ERR_NOENT)
    }

    fn is_read_only(&self, n: usize) -> crate::Result<bool> {
        Ok(self.unit(n)?.disk()?.geometry().is_read_only)
    }

    /// The numbers of the disks there are.
    fn numbers(&self) -> impl Iterator<Item = usize> {
        (0..NDISKS).filter(|&n| self.unit(n).is_ok())
    }

    fn len(&self, file: File) -> crate::Result<u64> {
        match file {
            File::Part(n, id) => {
                let unit = self.unit(n)?;
                Ok(unit.part(id)?.len(&unit.disk()?.geometry()))
            }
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
            File::Disk(n) if elem == b"ctl" => Some(File::Ctl(n)),
            File::Disk(n) => {
                let id = self.unit(n)?.parts.with(|parts| parts.named(elem).map(|part| part.id));
                id.map(|id| File::Part(n, id))
            }
            _ => None,
        };
        found.map(|file| file.qid().into()).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let file = File::of(chan.qid());
        let (disk, part);
        let name = match file {
            File::Root => core::str::from_utf8(crate::devroot::last_component(chan.name()))
                .map_err(|_| ERR_NOENT)?,
            File::Disk(n) => {
                disk = name(n);
                disk.as_ref()
            }
            File::Part(n, id) => {
                part = self.unit(n)?.part(id)?.name;
                part.as_str()
            }
            File::Ctl(_) => "ctl",
        };
        dev::record_with_len(dev::SD, chan.qid(), name, self.len(file)?).encode(buf)
    }

    fn length(&self, chan: &Chan) -> crate::Result<u64> {
        match File::of(chan.qid()) {
            file @ File::Part(..) => self.len(file),
            _ => Err(ERR_UNSUPPORTED),
        }
    }

    fn owner(&self, _qid: Qid) -> Owner {
        Owner::Host
    }

    /// The partitions of a read-only disk only read.
    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        let is_read_only = |n: usize| self.is_read_only(n) == Ok(true);
        Ok(match File::of(qid) {
            File::Root | File::Disk(_) => 0o555,
            File::Part(n, _) if is_read_only(n) => 0o440,
            File::Part(..) | File::Ctl(_) => 0o660,
        })
    }

    /// `OTRUNC` does nothing to the files, whose lengths can't change.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        let file = File::of(chan.qid());
        if let File::Root | File::Disk(_) = file {
            dev::open_directory(mode)?;
            return Ok(chan);
        }
        let writer = match mode & !OTRUNC {
            OREAD => None,
            OWRITE | ORDWR => Some(address(&chan)),
            _ => return Err(ERR_BADARG),
        };
        if let File::Part(n, id) = file {
            if writer.is_some() && self.is_read_only(n)? {
                return Err(ERR_PERM);
            }
            self.unit(n)?.parts.with(|parts| parts.open(id, writer))?;
        }
        Ok(chan)
    }

    /// Let others open the partition for writing, or delete it, when `chan` was what kept them.
    fn close(&self, chan: &Chan) -> crate::Result<()> {
        match File::of(chan.qid()) {
            File::Part(n, id) => self.unit(n)?.parts.with(|parts| parts.close(id, address(chan))),
            _ => Ok(()),
        }
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        match File::of(chan.qid()) {
            File::Root => {
                let children = self.numbers().map(|n| (File::Disk(n).qid(), name(n), 0));
                dev::read_records_with_len(dev::SD, offset, buf, children)
            }
            File::Disk(n) => {
                let unit = self.unit(n)?;
                let geometry = unit.disk()?.geometry();
                let ctl = (File::Ctl(n).qid(), Name::new(b"ctl")?, 0);
                let children = unit
                    .parts()
                    .map(|part| (File::Part(n, part.id).qid(), part.name, part.len(&geometry)));
                let children = core::iter::once(ctl).chain(children);
                dev::read_records_with_len(dev::SD, offset, buf, children)
            }
            File::Part(n, id) => {
                let unit = self.unit(n)?;
                match unit.place(id, offset, buf.len())? {
                    Some((at, len)) => read(unit.disk()?, at, &mut buf[..len]),
                    None => Ok(0),
                }
            }
            File::Ctl(n) => self.unit(n)?.read_control(offset, buf),
        }
    }

    fn write(&self, chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
        match File::of(chan.qid()) {
            File::Part(n, id) => {
                let (unit, is_read_only) = (self.unit(n)?, self.is_read_only(n)?);
                if is_read_only {
                    return Err(ERR_PERM);
                }
                match unit.place(id, offset, buf.len())? {
                    Some((at, len)) => {
                        let disk = unit.disk()?;
                        unit.writing.with_interruptible(|room| write(disk, room, at, &buf[..len]))
                    }
                    None if buf.is_empty() => Ok(0),
                    None => Err(ERR_PAST_END),
                }
            }
            File::Ctl(n) => self.unit(n)?.control(buf).map(|()| buf.len()),
            _ => Err(ERR_UNSUPPORTED),
        }
    }
}

#[cfg(test)]
mod tests;
