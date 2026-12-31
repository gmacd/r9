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

use core::sync::atomic::{AtomicU64, Ordering};

use alloc::sync::Arc;

use crate::chan::{Chan, Node, Private, Qid};
use crate::proc::{Maker, User};
use crate::shared::Shared;
use crate::sleep::Wait;
use crate::syscall::{OEXCL, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE};

/// The most bytes a path holds: the limit the open path enforces.
pub const PATH_MAX: usize = 256;

/// The error string for a path that is not absolute or holds a `..`.
pub const ERR_BADPATH: &str = "bad path";

/// The error string for a path with a control character in it.
pub const ERR_BADCHAR: &str = "bad character in file name";

/// The error string for an attach spec the device does not know.
pub const ERR_BADSPEC: &str = "bad attach specifier";

/// The error string for a name the directory does not hold.
pub const ERR_NOENT: &str = "file does not exist";

/// The error string for making a file under a name that is taken.
pub const ERR_EXISTS: &str = "file already exists";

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

/// The error string for a call whose sleep ended before what it waited for came,
/// because its process must not stay asleep.
pub const ERR_INTERRUPTED: &str = "interrupted";

/// The error string for a call the kernel has no memory to serve.
pub const ERR_NOMEM: &str = "out of memory";

/// The error string for an operation the device does not serve.
pub const ERR_UNSUPPORTED: &str = "unsupported";

/// The error string for an operation the caller may not do.
pub const ERR_PERM: &str = "permission denied";

/// The error a device returns for one that a file server gave, whose text the
/// device has put in the process's error string already.  The system calls leave
/// that string alone, and no server's text is ever taken for an error of the
/// kernel's own.
pub const ERR_SERVER: &str = "error from file server";

/// The error string for a name longer than [`NAME_MAX`].
pub const ERR_LONGNAME: &str = "name too long";

/// The error of a step that failed, kept while others are tried that may leave
/// the text of a server's error in the process in its place.
pub(crate) struct KeptError {
    err: &'static str,
    text: Option<crate::proc::ErrStr>,
}

impl KeptError {
    /// Keep `err`, the last error of the running process.
    pub(crate) fn new(err: &'static str) -> KeptError {
        KeptError { err, text: (err == ERR_SERVER).then(crate::proc::current_errstr) }
    }

    /// The error, whose text is the process's error string again.
    pub(crate) fn give(self) -> &'static str {
        if let Some(text) = self.text {
            crate::proc::set_errstr(core::str::from_utf8(text.as_bytes()).unwrap_or(""));
        }
        self.err
    }
}

/// The most bytes the name of a file a device makes holds.
pub const NAME_MAX: usize = 27;

/// The name of a file a device makes: text of one to [`NAME_MAX`] bytes.
#[derive(Clone, Copy)]
pub struct Name {
    bytes: [u8; NAME_MAX],
    len: u8,
}

impl Name {
    /// The name `name`, or an error when it is empty, too long or not text.
    pub fn new(name: &[u8]) -> crate::Result<Name> {
        if name.is_empty() || core::str::from_utf8(name).is_err() {
            return Err(ERR_BADPATH);
        }
        let mut bytes = [0u8; NAME_MAX];
        bytes.get_mut(..name.len()).ok_or(ERR_LONGNAME)?.copy_from_slice(name);
        Ok(Name { bytes, len: name.len() as u8 })
    }

    /// The name as text.
    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len as usize]).unwrap_or("")
    }
}

impl AsRef<str> for Name {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

/// Text of at most `MAX` bytes, for a file whose contents are made up when it is
/// read.  What doesn't fit is an error to write.
pub struct Text<const MAX: usize> {
    bytes: [u8; MAX],
    len: usize,
}

impl<const MAX: usize> Text<MAX> {
    /// The text `args` gives, up to the first piece that doesn't fit.
    pub fn format(args: core::fmt::Arguments) -> Self {
        let mut text = Text { bytes: [0; MAX], len: 0 };
        let _ = core::fmt::write(&mut text, args);
        text
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// Copy what follows `offset` into `buf`, as a read of a file does, and
    /// return how much that is.
    pub fn read_at(&self, offset: u64, buf: &mut [u8]) -> usize {
        read_at(self.as_bytes(), offset, buf)
    }
}

impl<const MAX: usize> AsRef<str> for Text<MAX> {
    fn as_ref(&self) -> &str {
        core::str::from_utf8(self.as_bytes()).unwrap_or("")
    }
}

impl<const MAX: usize> core::fmt::Write for Text<MAX> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let end = self.len + text.len();
        self.bytes.get_mut(self.len..end).ok_or(core::fmt::Error)?.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

/// Puts lines after one another into the part of a file that a read is for.
pub(crate) struct Lines<'a> {
    offset: u64,
    buf: &'a mut [u8],

    /// The bytes of the file before the next line, and those that are in `buf`.
    before: u64,
    done: usize,
}

impl<'a> Lines<'a> {
    /// For a read at `offset` into `buf`.
    pub(crate) fn new(offset: u64, buf: &'a mut [u8]) -> Self {
        Self { offset, buf, before: 0, done: 0 }
    }

    pub(crate) fn add<const MAX: usize>(&mut self, line: Text<MAX>) {
        self.add_bytes(line.as_bytes());
    }

    /// Add `bytes`, which may be a part of a line.
    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        let skip = self.offset.saturating_add(self.done as u64).saturating_sub(self.before);
        self.done += read_at(bytes, skip, &mut self.buf[self.done..]);
        self.before += bytes.len() as u64;
    }

    /// How much is in the buffer.
    pub(crate) fn len(&self) -> usize {
        self.done
    }
}

/// Text is added as it is written, and that ends early once the buffer is full.
impl core::fmt::Write for Lines<'_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        self.add_bytes(text.as_bytes());
        if self.done == self.buf.len() { Err(core::fmt::Error) } else { Ok(()) }
    }
}

/// Copy what `bytes`, the whole of a file, holds from `offset` on into `buf`, and return how much.
pub(crate) fn read_at(bytes: &[u8], offset: u64, buf: &mut [u8]) -> usize {
    let start = usize::try_from(offset).unwrap_or(bytes.len()).min(bytes.len());
    let n = buf.len().min(bytes.len() - start);
    buf[..n].copy_from_slice(&bytes[start..start + n]);
    n
}

/// Whose a file of a device is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Owner {
    /// The host's owner, whoever that is now.
    Host,
    /// Whoever asks.
    Caller,
    /// Who made it, and is not the host's owner.
    Maker(Maker),
    /// Only the server knows, which makes the file's stat record and checks who does what.
    Server,
}

impl Owner {
    /// The owner of what the running process makes.
    pub fn of_new() -> Owner {
        Maker::caller().map_or(Owner::Host, Owner::Maker)
    }
}

/// What a device keeps in a table for a file that somebody made.
pub trait Made {
    fn name(&self) -> &Name;
    fn owner(&self) -> Owner;
}

/// Put `new` in a free one of the first `places` of `table`, or fail with `full`.  One of the same name
/// is an error, unless the host's owner makes `new` and somebody else made the other: that is taken
/// out and returned, to drop after the hold of the table.  So nobody can keep a name from the host's
/// owner, however often they make it.  When `is_exclusive` nobody's is taken.
pub fn put_made<T: Made>(
    table: &mut [Option<T>],
    places: usize,
    new: T,
    full: &'static str,
    is_exclusive: bool,
) -> crate::Result<Option<T>> {
    let same = |slot: &&mut Option<T>| {
        slot.as_ref().is_some_and(|other| other.name().as_str() == new.name().as_str())
    };
    if let Some(slot) = table.iter_mut().find(same) {
        let is_others = slot.as_ref().is_some_and(|other| other.owner() != Owner::Host);
        let is_taken = is_others && new.owner() == Owner::Host && !is_exclusive;
        return if is_taken { Ok(slot.replace(new)) } else { Err(ERR_EXISTS) };
    }
    *table[..places].iter_mut().find(|slot| slot.is_none()).ok_or(full)? = Some(new);
    Ok(None)
}

/// A device: the files it serves in its own tree.  Every operation
/// defaults to failing, so a device implements only what it serves.
///
/// A device may keep a state for each Chan, a [`Private`].  It makes one for a
/// new Chan in [`attach`](Dev::attach), [`walk`](Dev::walk),
/// [`clone`](Dev::clone) and [`create`](Dev::create), and gets each back
/// exactly once: by [`close`](Dev::close) from a Chan that was opened or
/// created, by [`release`](Dev::release) from any other, or by
/// [`remove`](Dev::remove).  A step that fails keeps no state it made.
///
/// Every operation is called in process context with interrupts enabled and no
/// name-space lock held, and may sleep.
pub trait Dev: Sync {
    /// The device's root, where the walk of a `#` name starts, for one new
    /// Chan.  `spec` is what the name holds between the device letter and its
    /// first `/`, and its meaning is the device's own.  The root is in the
    /// tree of instance 0: a device with more trees makes the Chans of their
    /// roots itself, with [`Chan::root`] and a [`new_instance`].  The default
    /// refuses, for a device with no root to walk.
    fn attach(&self, _spec: &[u8]) -> crate::Result<Node> {
        Err(ERR_UNSUPPORTED)
    }

    /// The child `elem` of the directory `dir` for one new Chan, or an error
    /// when the device holds no such child: the device is served the
    /// directory's Chan as well as the element, so a device with more
    /// than one directory can tell them apart.  The state of `dir` stays its
    /// own.
    fn walk(&self, _dir: &Chan, _elem: &[u8]) -> crate::Result<Node> {
        Err(ERR_NOENT)
    }

    /// The state for a second Chan, not open, on the file `chan` names, for 9P
    /// a walk of no names to a new fid.  `chan` is one the name space holds,
    /// which is never open.  The default is none, for a device that knows a
    /// file by its qid.
    fn clone(&self, _chan: &Chan) -> crate::Result<Private> {
        Ok(Private::None)
    }

    /// Write the 9P2000 stat record of `chan` into `buf`, returning its
    /// length, or an error when the device does not serve the stat or
    /// the buffer is too small to hold the record.
    fn stat(&self, _chan: &Chan, _buf: &mut [u8]) -> crate::Result<usize> {
        Err(ERR_UNSUPPORTED)
    }

    /// Whose the device's file `qid` is.  There is no default, so that no device forgets it.
    fn owner(&self, qid: Qid) -> Owner;

    /// The permissions of the device's file `qid`, which its stat records show and which
    /// [`open`] and [`create`] check.  This says what each may do, so the device itself checks
    /// only what its file can do at all.  The error for a file that nothing can be done with, as
    /// when it is gone, is what the open fails with.
    fn perm(&self, qid: Qid) -> crate::Result<u32>;

    /// How long the file `chan` names is now, or an error when the device knows no
    /// length for it, which is the default.
    fn length(&self, _chan: &Chan) -> crate::Result<u64> {
        Err(ERR_UNSUPPORTED)
    }

    /// The version of what the file `chan` names holds now, which with the file's
    /// [`Place`](crate::chan::Place) names its contents: whoever finds the same version again
    /// finds the same bytes, and there were no others in between.  The default is none, for a
    /// device that can't promise that, and so the text of a program there is never shared.
    /// This leaves the error string of the process as it is.
    fn version(&self, _chan: &Chan) -> Option<u32> {
        None
    }

    /// Open the file `chan` names with `mode` and return the Chan to use.
    /// That is `chan`, or, for a file that stands for another one, a Chan
    /// that is open already and keeps the mode it has: the device must check
    /// the access `mode` asks for against that one, and fail when it is more.
    /// `chan` then drops, and is released, as it is when the open fails.
    /// For a directory it is always `chan`, which may hold a union.  The
    /// device serves [`OTRUNC`](crate::syscall::OTRUNC) here and
    /// [`ORCLOSE`](crate::syscall::ORCLOSE) in its [`close`](Dev::close), or
    /// refuses them.
    fn open(&self, _chan: Arc<Chan>, _mode: u64) -> crate::Result<Arc<Chan>> {
        Err(ERR_UNSUPPORTED)
    }

    /// Whether the file `qid` is one that somebody made here, whose name the host's owner takes from
    /// them by a [`create`](Dev::create), as [`put_made`] does.
    fn is_made(&self, _qid: Qid) -> bool {
        false
    }

    /// Make the file `name` in the directory `dir` with the permissions
    /// `perm`, where [`DMDIR`](ninep::DMDIR) asks for a directory, and return
    /// a Chan for it, made with [`Chan::child`] and open with `mode`.  The
    /// state of `dir` stays its own, so the new Chan needs another.  Fails
    /// with [`ERR_EXISTS`] when the directory holds the name.  Only a device with an
    /// [`is_made`](Dev::is_made) has to look at [`OEXCL`](crate::syscall::OEXCL) in `mode`, and
    /// takes the name from nobody then.
    fn create(
        &self,
        _dir: &Chan,
        _name: &[u8],
        _mode: u64,
        _perm: u32,
    ) -> crate::Result<Arc<Chan>> {
        Err(ERR_UNSUPPORTED)
    }

    /// Close `chan`, which was opened or created, and take back its state: a
    /// Chan that was not is [released](Dev::release) instead.  The default does
    /// nothing and succeeds: a device with no close action serves every Chan it
    /// opens, and no device fails a close, so the last reference to a Chan can
    /// run its device's close as it drops.
    ///
    /// The process that calls this may be ending, and may have no descriptor,
    /// name-space or environment group by then, so a close must not ask for
    /// them.  A device that waits for another process to answer must not wait
    /// for one that cannot, such as the caller itself: a process may hold the
    /// last reference to a file it serves.
    fn close(&self, _chan: &Chan) -> crate::Result<()> {
        Ok(())
    }

    /// Take back the state of `chan`, which is going away and was never
    /// opened.  The default does nothing.  What [`close`](Dev::close) says of
    /// the process that calls it holds here too.
    fn release(&self, _chan: &Chan) {}

    /// Read up to `buf.len()` bytes from `chan` at `offset` into `buf`,
    /// returning the number read; zero is the end of the file.  The
    /// syscall picks the offset: the Chan's own when the call asked for
    /// -1, the caller's otherwise.  A device is served the offset to
    /// read at and never reads the Chan's own.  A read of a directory's
    /// Chan returns whole stat records, as many as fit, the offset
    /// counting the bytes of records returned so far; a buffer too
    /// small for the next record is an error when nothing fits.  The
    /// records are always whole, but a directory that changes between two
    /// reads, or during one, may have an entry missed or given twice.
    fn read(&self, _chan: &Chan, _offset: u64, _buf: &mut [u8]) -> crate::Result<usize> {
        Err(ERR_UNSUPPORTED)
    }

    /// Write `buf` to `chan` at `offset`, returning the number written.
    /// The syscall picks the offset as [`Dev::read`] says, and a device
    /// never reads the Chan's own.
    fn write(&self, _chan: &Chan, _offset: u64, _buf: &[u8]) -> crate::Result<usize> {
        Err(ERR_UNSUPPORTED)
    }

    /// Remove the file `chan` names, which need not be open, and take back
    /// the state of `chan`, whether the remove succeeds or fails: a 9P remove
    /// clunks either way.  The Chan is not closed or released after this.  A
    /// remove that fails leaves the file, for another walk to find.  The
    /// default takes the state back and refuses.
    fn remove(&self, chan: &Chan) -> crate::Result<()> {
        take_back(self, chan);
        Err(ERR_UNSUPPORTED)
    }

    /// Change the stat of the file `chan` names, which may be open in any mode or
    /// not, to the 9P2000 record that is the whole of `buf`.  The fields that are
    /// as in [`Stat::unchanged`](ninep::Stat::unchanged) stay as they are.  The
    /// device decides what may change, and changes all of it or nothing.  The
    /// `wstat` calls have checked that the record is well formed and that a name in
    /// it passes [`check_elem`](crate::path::check_elem), and nothing else.
    fn wstat(&self, _chan: &Chan, _buf: &[u8]) -> crate::Result<()> {
        Err(ERR_UNSUPPORTED)
    }

    /// The memory that the file `chan` names stands for, for a process to attach.
    fn memory(&self, _chan: &Arc<Chan>) -> crate::Result<Arc<Shared>> {
        Err(ERR_UNSUPPORTED)
    }

    /// The device as a carrier of 9P, when its files can be.
    fn connection(&self) -> Option<&dyn Connection> {
        None
    }
}

/// The bytes a stream that carries 9P has room for beyond what any other write may
/// fill, for [`offer_spare`](Connection::offer_spare).
pub const SPARE: usize = 3 * 1024;

/// What a device whose files can carry 9P does for the mount device.  A message
/// goes in whole and in one step, so messages do not mix, whoever sends them.
pub trait Connection: Sync {
    /// Read what is waiting for `chan`, up to the length of `buf`, sleeping as
    /// `wait` says while there is nothing.  Zero is the end of the stream.  Fails
    /// with [`ERR_INTERRUPTED`] only when it has taken nothing.
    fn receive(&self, chan: &Chan, buf: &mut [u8], wait: Wait) -> crate::Result<usize>;

    /// Write the whole of `message`, of [`IOUNIT`](crate::syscall::IOUNIT) bytes at
    /// most, to `chan`, sleeping as `wait` says while there is no room for all of it.
    /// Fails with nothing written, with [`ERR_INTERRUPTED`] when the sleep is
    /// interrupted.
    fn send(&self, chan: &Chan, message: &[u8], wait: Wait) -> crate::Result<()>;

    /// Write the whole of `message` to `chan` and return true, or write nothing
    /// and return false when there is no room for all of it now.  It goes ahead of those
    /// who wait for room, and into the [`SPARE`] bytes too.  This does not sleep.
    fn offer_spare(&self, chan: &Chan, message: &[u8]) -> crate::Result<bool>;

    /// End the stream, both ways, as the close of `chan` will: whoever sleeps in
    /// a read or write of either end is woken, and the other end reads what it
    /// has not read yet and then the end of the file.
    fn hang_up(&self, chan: &Chan);
}

/// Close `chan` when it is open and release it otherwise.  No device fails a
/// close, so its result has nowhere to go.
fn take_back(dev: &(impl Dev + ?Sized), chan: &Chan) {
    if chan.mode().is_some() {
        let _ = dev.close(chan);
    } else {
        dev.release(chan);
    }
}

/// One device in the table: the letter it goes by and the device.
pub struct Device {
    /// The letter the device goes by, as in `#c`.
    pub letter: u8,
    /// The device itself.
    pub dev: &'static dyn Dev,
}

/// The device table, by the letter the device goes by: `r` is the root,
/// `c` is the console, `|` is the pipes, `e` is the environment, `d` is the
/// open descriptors, `s` is the posted files, `w` is the watchdog, `$` is PCI,
/// `p` is the processes, `f` is the framebuffer, `M` is what is mounted from
/// file servers, `g` is the segments, `S` is the disks, `i` is the mouse and the keyboard,
/// `A` is sound and `u` is USB.  A Chan names its device by its index here.
/// The test build holds two more devices: `t`, which counts what it is asked
/// to do, and `T`, a connection to a file server the tests script.
pub static DEVICES: &[Device] = &[
    Device { letter: b'r', dev: &crate::devroot::Devroot },
    Device { letter: b'c', dev: &crate::cons::Console },
    Device { letter: b'|', dev: &crate::devpipe::Pipes },
    Device { letter: b'e', dev: &crate::devenv::Env },
    Device { letter: b'd', dev: &crate::devdup::Dup },
    Device { letter: b's', dev: &crate::devsrv::Srv },
    Device { letter: b'w', dev: &crate::devwd::WATCHDOG },
    Device { letter: b'$', dev: &crate::devpci::Pci },
    Device { letter: b'p', dev: &crate::devproc::Processes },
    Device { letter: b'f', dev: &crate::devfb::FRAMEBUFFER },
    Device { letter: b'M', dev: &crate::devmnt::Mount },
    Device { letter: b'g', dev: &crate::devseg::Segments },
    Device { letter: b'S', dev: &crate::devsd::DISKS },
    Device { letter: b'i', dev: &crate::devinput::INPUTS },
    Device { letter: b'A', dev: &crate::devaudio::AUDIO },
    Device { letter: b'u', dev: &crate::devusb::USB },
    #[cfg(test)]
    Device { letter: b't', dev: &crate::chan::tests::Counting },
    #[cfg(test)]
    Device { letter: b'T', dev: &crate::devmnt::tests::Script },
];

/// The index of the root device in [`DEVICES`].
pub const ROOT: usize = 0;

/// The index of the console device in [`DEVICES`].
pub const CONSOLE: usize = 1;

/// The index of the pipe device in [`DEVICES`].
pub const PIPE: usize = 2;

/// The index of the environment device in [`DEVICES`].
pub const ENV: usize = 3;

/// The index of the descriptor device in [`DEVICES`].
pub const DUP: usize = 4;

/// The index of the posted files' device in [`DEVICES`].
pub const SRV: usize = 5;

/// The index of the watchdog device in [`DEVICES`].
pub const WATCHDOG: usize = 6;

/// The index of the PCI device in [`DEVICES`].
pub const PCI: usize = 7;

/// The index of the processes' device in [`DEVICES`].
pub const PROC: usize = 8;

/// The index of the framebuffer device in [`DEVICES`].
pub const FB: usize = 9;

/// The index of the mount device in [`DEVICES`].
pub const MOUNT: usize = 10;

/// The index of the segment device in [`DEVICES`].
pub const SEGMENT: usize = 11;

/// The index of the disk device in [`DEVICES`].
pub const SD: usize = 12;

/// The index of the input device in [`DEVICES`].
pub const INPUT: usize = 13;

/// The index of the sound device in [`DEVICES`].
pub const AUDIO: usize = 14;

/// The index of the USB device in [`DEVICES`].
pub const USB: usize = 15;

/// The index of the counting test device in [`DEVICES`].
#[cfg(test)]
pub const COUNTING: usize = 16;

/// The index of the scripted connection in [`DEVICES`].
#[cfg(test)]
pub const SCRIPT: usize = 17;

/// The number the next instance of a device takes.
static NEXT_INSTANCE: AtomicU64 = AtomicU64::new(1);

/// A number for a new tree of a device, which no tree has had: files of two
/// instances are different places, whatever their qids.  0 is for a device
/// that has one tree.
pub fn new_instance() -> u64 {
    NEXT_INSTANCE.fetch_add(1, Ordering::Relaxed)
}

/// The number of the device in the stat records of the files of `instance`.
pub fn number_of(instance: u64) -> u32 {
    instance as u32
}

/// A new Chan, reached by `name` and not open, for the child `elem` of the
/// directory `dir`, or an error when the device holds no such child.
pub fn walk(dir: &Chan, elem: &[u8], name: &[u8]) -> crate::Result<Arc<Chan>> {
    dir.sibling(DEVICES[dir.dev()].dev.walk(dir, elem)?, name)
}

/// A new Chan, reached by `name` and not open, for the root of the device
/// `dev`, attached with `spec`.
pub fn attach(dev: usize, spec: &[u8], name: &[u8]) -> crate::Result<Arc<Chan>> {
    Chan::root(dev, 0, DEVICES[dev].dev.attach(spec)?, name)
}

/// The state of a second Chan on the file `chan` names, for
/// [`Chan::again`] and [`Chan::of_union`], which make that Chan.
pub(crate) fn clone(chan: &Chan) -> crate::Result<Private> {
    DEVICES[chan.dev()].dev.clone(chan)
}

/// Write the 9P2000 stat record of `chan` into `buf`, asking its device.
pub fn stat(chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
    DEVICES[chan.dev()].dev.stat(chan, buf)
}

/// How long the file `chan` names is now, asking its device.  This may sleep.
pub fn length(chan: &Chan) -> crate::Result<u64> {
    DEVICES[chan.dev()].dev.length(chan)
}

/// The version of what the file `chan` names holds now, asking its device, as
/// [`Dev::version`] says.  This may sleep.
pub fn version(chan: &Chan) -> Option<u32> {
    DEVICES[chan.dev()].dev.version(chan)
}

/// The length in the stat record that `dev` gives for `chan`, for the
/// [`length`](Dev::length) of a device whose records have it.
pub(crate) fn length_in_stat(dev: &impl Dev, chan: &Chan) -> crate::Result<u64> {
    let mut record = [0u8; RECORD_MAX];
    let n = dev.stat(chan, &mut record)?;
    Ok(ninep::Stat::decode(&record[..n])?.length)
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

/// Change the stat of the file `chan` names to the record that is the whole of
/// `buf`, asking its device, as [`Dev::wstat`] says.
pub fn wstat(chan: &Chan, buf: &[u8]) -> crate::Result<()> {
    DEVICES[chan.dev()].dev.wstat(chan, buf)
}

/// Fail unless the running process may do with the file `qid` of `dev` what the bits `needs` say:
/// 4 to read, 2 to write and 1 to execute.  Everybody has the rights of others, the host's owner
/// also those of the group, and the owner all three.  What any of them allows is allowed.
pub(crate) fn check(dev: &dyn Dev, qid: Qid, needs: u32) -> crate::Result<()> {
    let classes = match dev.owner(qid) {
        Owner::Server => return Ok(()),
        Owner::Caller => 0o111,
        Owner::Host if crate::proc::is_host_owner() => 0o111,
        Owner::Maker(maker) if maker.is_caller() => 0o111,
        Owner::Maker(_) if crate::proc::is_host_owner() => 0o011,
        Owner::Host | Owner::Maker(_) => 0o001,
    };
    let perm = dev.perm(qid)?;
    let bits = [0, 3, 6].into_iter().filter(|class| classes >> class & 1 != 0);
    let allowed = bits.fold(0, |bits, class| bits | perm >> class & 7);
    if needs & !allowed == 0 { Ok(()) } else { Err(ERR_PERM) }
}

/// Fail with [`ERR_PERM`] unless the running process may remove the file `qid`, now or at a
/// close.  One that is gone gives the error of its device.
fn check_remove(dev: &dyn Dev, qid: Qid) -> crate::Result<()> {
    dev.perm(qid)?;
    let is_owner = match dev.owner(qid) {
        Owner::Caller | Owner::Server => true,
        Owner::Host => false,
        Owner::Maker(maker) => maker.is_caller(),
    };
    if is_owner || crate::proc::is_host_owner() { Ok(()) } else { Err(ERR_PERM) }
}

/// What [`check`] needs for an open with `mode`.
fn open_needs(mode: u64) -> u32 {
    let access = match mode & 3 {
        OREAD => 4,
        OWRITE => 2,
        ORDWR => 6,
        _ => 1,
    };
    if mode & OTRUNC != 0 { access | 2 } else { access }
}

/// Open the file `chan` names with `mode`, asking its device, and return the
/// Chan to use from now on, which keeps the mode.  The members of a union
/// directory are opened with it.  [`OCEXEC`](crate::syscall::OCEXEC) is about
/// the descriptor and not the file, so it is no part of `mode`.  Fails with [`ERR_PERM`] when the
/// running process has not the right to.
pub fn open(chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
    let dev = DEVICES[chan.dev()].dev;
    check(dev, chan.qid(), open_needs(mode))?;
    if mode & ORCLOSE != 0 {
        check_remove(dev, chan.qid())?;
    }
    let opened = dev.open(chan, mode)?;
    if opened.set_open(mode) {
        opened.open_members()?;
    }
    Ok(opened)
}

/// Make the file `name` in the directory `dir` with `perm`, asking the
/// directory's device, and return the Chan of it, open with `mode`, as
/// [`open`] does.  Fails with [`ERR_PERM`] when the running process may not write the directory.
pub fn create(dir: &Chan, name: &[u8], mode: u64, perm: u32) -> crate::Result<Arc<Chan>> {
    let dev = DEVICES[dir.dev()].dev;
    check(dev, dir.qid(), 2)?;
    let made = dev.create(dir, name, mode, perm)?;
    made.set_open(mode & !OEXCL);
    Ok(made)
}

/// Whether a create of the name of `chan` goes to the device though the file is there: the running
/// process is the host's owner's, who takes the name if somebody else made it.  Whose it is
/// [`put_made`] finds out, in the hold in which it takes it, as it may change until then.
pub fn is_for_device(chan: &Chan) -> bool {
    DEVICES[chan.dev()].dev.is_made(chan.qid()) && Owner::of_new() == Owner::Host
}

/// Remove the file `chan` names, asking its device, which takes back what it
/// keeps for `chan` even when it fails, as [`Dev::remove`] says: nothing more
/// can be done with `chan`, so this takes the caller's reference to it.  A
/// remove by way of another reference fails.  Only the owner of the file and the host's may.
pub fn remove(chan: Arc<Chan>) -> crate::Result<()> {
    let dev = DEVICES[chan.dev()].dev;
    check_remove(dev, chan.qid())?;
    if !chan.set_gone() {
        return Err(ERR_NOENT);
    }
    dev.remove(&chan)
}

/// Give back to its device what it keeps for `chan`, for the last reference as
/// it drops, which must be with interrupts enabled.
pub(crate) fn give_back(chan: &Chan) {
    debug_assert!(crate::arch::islo(), "a Chan dropped with interrupts masked");
    take_back(DEVICES[chan.dev()].dev, chan);
}

/// The memory that the file `chan` names stands for, asking its device.  Fails unless
/// the Chan is open to read.
pub fn memory(chan: &Arc<Chan>) -> crate::Result<Arc<Shared>> {
    chan.check_readable()?;
    DEVICES[chan.dev()].dev.memory(chan)
}

/// The device of `chan` as a carrier of 9P, when its files can be.
pub fn connection(chan: &Chan) -> Option<&'static dyn Connection> {
    DEVICES[chan.dev()].dev.connection()
}

/// Read up to `buf.len()` bytes from the file `chan` names at `offset`
/// into `buf`, asking its device.  Fails unless the Chan is open to read.
pub fn read(chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    chan.check_readable()?;
    DEVICES[chan.dev()].dev.read(chan, offset, buf)
}

/// Write `buf` to the file `chan` names at `offset`, asking its device.  Fails
/// unless the Chan is open to write.
pub fn write(chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
    chan.check_writable()?;
    DEVICES[chan.dev()].dev.write(chan, offset, buf)
}

/// The stat record of a file of a device, which has the names of its owner.
pub struct Record<'a> {
    dev: usize,
    qid: Qid,
    name: &'a str,
    length: u64,
    uid: User,
    gid: User,
}

impl Record<'_> {
    /// The record, with the permissions that [`Dev::perm`] gives, the directory bit when the qid
    /// says directory, and no times.  A file that is only its server's has the host's owner.
    pub fn stat(&self) -> ninep::Stat<'_> {
        let Device { letter, dev } = &DEVICES[self.dev];
        ninep::Stat {
            ty: (*letter).into(),
            dev: 0,
            qid: self.qid,
            mode: dev.perm(self.qid).unwrap_or(0)
                | if self.qid.is_dir() { ninep::DMDIR } else { 0 },
            atime: 0,
            mtime: 0,
            length: self.length,
            name: self.name,
            uid: self.uid.as_str(),
            gid: self.gid.as_str(),
            muid: self.uid.as_str(),
        }
    }

    /// Write the record into `buf`, as [`Stat::encode`](ninep::Stat::encode) does.
    pub fn encode(&self, buf: &mut [u8]) -> crate::Result<usize> {
        self.stat().encode(buf)
    }
}

/// The stat record of the file `name` on device `dev` with qid `qid`, and no length.
pub fn record_of(dev: usize, qid: Qid, name: &str) -> Record<'_> {
    record_with_len(dev, qid, name, 0)
}

/// The stat record of the file `name` on device `dev` with qid `qid`
/// and the byte length `length`.
pub fn record_with_len(dev: usize, qid: Qid, name: &str, length: u64) -> Record<'_> {
    let gid = crate::proc::host_owner();
    let uid = match DEVICES[dev].dev.owner(qid) {
        Owner::Host | Owner::Server => gid,
        Owner::Caller => crate::proc::user(),
        Owner::Maker(maker) => maker.user(),
    };
    Record { dev, qid, name, length, uid, gid }
}

/// The most bytes a stat record holds: the header's bytes plus four
/// strings of [`NAME_LEN`](crate::chan::NAME_LEN) bytes each with their
/// lengths — the bound the directory read's scratch buffer holds.
pub(crate) const RECORD_MAX: usize =
    ninep::HEADER_LEN + 4 * (ninep::STR_HEADER_LEN + crate::chan::NAME_LEN);

/// The most bytes that the stat record of a file of the kernel's own holds, whose users have names of
/// at most [`USER_LEN`](crate::proc::USER_LEN) bytes.
const OWN_RECORD_MAX: usize = ninep::HEADER_LEN
    + 4 * ninep::STR_HEADER_LEN
    + crate::chan::NAME_LEN
    + 3 * crate::proc::USER_LEN;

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
pub fn read_records_with_len(
    dev: usize,
    offset: u64,
    buf: &mut [u8],
    children: impl Iterator<Item = (Qid, impl AsRef<str>, u64)>,
) -> crate::Result<usize> {
    let mut written = 0;
    let mut before = 0u64;
    for (qid, name, length) in children {
        let mut scratch = [0u8; OWN_RECORD_MAX];
        let n = record_with_len(dev, qid, name.as_ref(), length).encode(&mut scratch)?;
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
/// directory's stat records, and nothing else — a directory holds records,
/// not bytes, so a mode that writes or truncates fails, and no device removes
/// one on close.
pub fn open_directory(mode: u64) -> crate::Result<()> {
    if mode == crate::syscall::OREAD { Ok(()) } else { Err(ERR_BADARG) }
}

#[cfg(test)]
mod tests;
