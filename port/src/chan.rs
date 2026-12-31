//! Chan: an open file or a place in a tree — which device, the device's
//! identity for the file, an offset, the open mode, what the device keeps
//! for it, and the name it was reached by.  A Chan is shared by reference
//! count as an `Arc<Chan>`: the parts that never change after the Chan is
//! made are plain fields, and the mutable parts — the offset, the open
//! mode and what the device keeps — sit behind a lock, so a Chan shared
//! between processes keeps one of each.  Making a Chan fails when there is no
//! memory for it.
//!
//! A walk makes a Chan that is not open: it names a file, and does not read
//! or write.  [`dev::open`](crate::dev::open) and
//! [`dev::create`](crate::dev::create) give an open one.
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
//! The Chan of a union directory reads its members one after another, each
//! through a Chan of its own that the open of the union opens and the drop of
//! the union's Chan closes.
//!
//! What a device keeps for a Chan is that Chan's alone: a second Chan on the
//! same file is made by [`Chan::again`], which asks the device for a state of
//! its own.  The last reference gives it back as it drops, once, by the
//! device's close when the Chan is open and by its release when it is not,
//! and by neither when a remove has given it back already.  Either may sleep —
//! a 9P clunk will — so the last reference must be dropped in process context
//! with no lock held and interrupts enabled.
//! What takes a Chan out of a descriptor group that lives on, a close or an
//! exec, takes it out under the lock and drops it after releasing it.  The last
//! reference to an [`FdGroup`](crate::fd::FdGroup) drops the group's Chans in
//! place, with no lock held.

use alloc::{boxed::Box, sync::Arc};

use crate::dev::{ERR_BADARG, ERR_BADUSE, ERR_INTERRUPTED, ERR_NOMEM};
use crate::devcons::RawHold;
use crate::devenv::EnvGroup;
use crate::devmnt::Mounted;
use crate::devusb::Asked;
use crate::lock::IrqLock;
use crate::namespace::NUNION;
use crate::proc::SpaceId;
use crate::qlock::QLock;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The identity of a file a device gives, [`Qid`], and the bit of its
/// type that marks a directory, [`QTDIR`]: the one definition lives in
/// the 9P crate, which the stat records and the Chans share.
pub use ninep::{QTDIR, Qid};

/// The most bytes a Chan's name holds, not counting the terminator.
pub const NAME_LEN: usize = 256;

/// The error string for a read or write a process asks for on a connection the
/// kernel has claimed.
pub const ERR_CLAIMED: &str = "connection is only for mounts";

/// The error string for claiming a connection a process is reading or writing.
pub const ERR_INUSE: &str = "file is in use";

/// The bits of an open mode that say read, write, both or execute; the rest
/// are flags.
const OPEN_MASK: u64 = 3;

/// What a device hands back for a new Chan: the file's qid, and what the device
/// keeps for that one Chan.  Whoever takes a node makes a Chan of it at once,
/// since only a Chan gives the state back.
#[must_use]
pub struct Node {
    /// The device's identity for the file.
    pub qid: Qid,
    /// What the device keeps for the Chan.
    pub private: Private,
}

/// The node of a device that knows a file by its qid alone.
impl From<Qid> for Node {
    fn from(qid: Qid) -> Node {
        Node { qid, private: Private::None }
    }
}

/// Where a file is: the device's index in the device table, which of the
/// device's trees the file is in, and the file's qid in that tree.
#[derive(Clone, Copy)]
pub struct Place {
    /// The index of the device in the device table.
    pub dev: usize,
    /// The tree, 0 for a device that has one and otherwise a number
    /// [`new_instance`](crate::dev::new_instance) gave.
    pub instance: u64,
    /// The device's identity for the file.
    pub qid: Qid,
}

impl Place {
    /// Whether `other` is the same file: the same device, instance, qid path
    /// and qid type.  The qid's version counts the file's changes, so it does
    /// not tell files apart.
    pub fn is(&self, other: Place) -> bool {
        (self.dev, self.instance) == (other.dev, other.instance)
            && (self.qid.path, self.qid.ty) == (other.qid.path, other.qid.ty)
    }
}

/// The Chans of a union's members in order, the empty slots last.
pub type Members = [Option<Arc<Chan>>; NUNION];

/// The parts of a Chan that change while it is open: the offset reads and
/// writes go to, the mode it was opened with, which is `None` until it is
/// open, what the device keeps for the Chan, whether a remove has given that
/// back, whether the Chan is a connection the kernel has claimed, and the number
/// of reads and writes that processes have under way on it.
struct State {
    offset: u64,
    mode: Option<u64>,
    private: Private,
    gone: bool,
    claimed: bool,
    transfers: usize,
}

/// What a device keeps for one Chan, which is only for the device to use.  A
/// clone of it is another look at the same state and not a state for a second
/// Chan, which [`Dev::clone`](crate::dev::Dev::clone) makes.
#[derive(Clone, Default)]
pub enum Private {
    /// Nothing.
    #[default]
    None,
    /// The environment group an open file of the environment device is in.
    Env(Arc<EnvGroup>),
    /// Whether an open file of the console's holds it raw.
    Console(Arc<RawHold>),
    /// The session and the fid of a file in a mounted tree.
    Mount(Mounted),
    /// The request that an open endpoint 0 of the USB device has to answer.
    Usb(Arc<Asked>),
    /// The memory that an open file of a process's is of, or `None` for a kernel process.
    Memory(Option<SpaceId>),
    /// The number the test device gave the Chan.
    #[cfg(test)]
    Counted(u64),
}

/// Where a read of a union directory starts: a member, by its index, and the
/// offset in that member.
#[derive(Clone, Copy)]
struct Cursor {
    member: usize,
    offset: u64,
}

impl Cursor {
    /// The start of the first member.
    const START: Cursor = Cursor { member: 0, offset: 0 };
}

/// How far the reads of a union directory have come: where the next one
/// starts, and the Chans the members are read through, opened and closed with
/// the union's Chan.  A member that did not open has none.
struct Reading {
    next: Cursor,
    opened: Members,
}

/// What the Chan of a union directory holds beyond a plain one's: the Chans
/// of the members, taken from the mount table when the union was looked up,
/// and the sleeping lock every read and seek of the union takes turns on.
struct Union {
    members: Members,
    reading: QLock<Reading>,
}

impl Reading {
    /// Read into `buf` at `from` and return the number of bytes read and
    /// where the read after this one starts.  A read gives records of one
    /// member, the first from `from` on that has any left.  A member that
    /// did not open or does not read is passed over, as in Plan 9, but a
    /// buffer too short for the next record, running out of memory, and an
    /// interruption fail the read, so that no record is lost.
    fn read(&self, from: Cursor, buf: &mut [u8]) -> crate::Result<(usize, Cursor)> {
        let mut at = from;
        while let Some(member) = self.opened.get(at.member) {
            match member.as_ref().map(|chan| crate::dev::read(chan, at.offset, buf)) {
                Some(Ok(n)) if n > 0 => {
                    return Ok((n, Cursor { offset: at.offset + n as u64, ..at }));
                }
                Some(Err(err @ (ninep::ERR_SHORT | ERR_NOMEM | ERR_INTERRUPTED))) => {
                    return Err(err);
                }
                _ => at = Cursor { member: at.member + 1, offset: 0 },
            }
        }
        Ok((0, at))
    }
}

/// An open file: the device that serves it, the device's identity for it,
/// the name it was reached by, its mutable state behind a lock, and the
/// sleeping lock the reads at the Chan's own offset take turns on.  The
/// device index is an index into the device table in [`crate::dev`], and
/// the device serves the Chan's reads and writes.  The sleeping lock covers
/// the reads at the Chan's own offset and every read and seek of a
/// directory; a write at the Chan's own offset reserves its range under the
/// state lock instead.  The Chan of a union directory names the first member
/// and holds the rest in a [`Union`], whose own sleeping lock its reads and
/// seeks take instead.
pub struct Chan {
    dev: usize,
    instance: u64,
    qid: Qid,
    name: [u8; NAME_LEN],
    name_len: usize,
    state: IrqLock<State>,
    reading: QLock<()>,
    union: Option<Box<Union>>,
}

impl Chan {
    /// A Chan, not open, for the root `node` of the tree `instance` of the
    /// device `dev`, reached by `name`.  Only the device itself and
    /// [`dev::attach`](crate::dev::attach) make one.
    ///
    /// Every constructor cuts the name at [`NAME_LEN`] bytes, and gives the
    /// node's state back to the device when there is no memory for the Chan.
    pub fn root(dev: usize, instance: u64, node: Node, name: &[u8]) -> crate::Result<Arc<Chan>> {
        let Node { qid, private } = node;
        Chan::make(Place { dev, instance, qid }, private, name, None, None)
    }

    /// A Chan of the first tree of the device `dev` for the file `qid`, open
    /// with `mode`, for a device whose files are open from the start and that
    /// knows them by qid.  When there is no memory for the Chan the file is
    /// closed, as by its drop.
    pub fn new_open(dev: usize, qid: Qid, name: &[u8], mode: u64) -> crate::Result<Arc<Chan>> {
        Chan::make(Place { dev, instance: 0, qid }, Private::None, name, Some(mode), None)
    }

    /// Another Chan on the same file, reached by `name` and not open, with a
    /// state of its own that the device makes.  Not for a Chan that was
    /// removed.  This may sleep.
    pub fn again(&self, name: &[u8]) -> crate::Result<Arc<Chan>> {
        self.sibling(Node { qid: self.qid, private: crate::dev::clone(self)? }, name)
    }

    /// A Chan, not open, for the file `node` in the same tree of the same
    /// device, reached by `name`.
    pub(crate) fn sibling(&self, node: Node, name: &[u8]) -> crate::Result<Arc<Chan>> {
        Chan::root(self.dev, self.instance, node, name)
    }

    /// A Chan, not open, for the file `node` that is `elem` in this directory,
    /// named below the directory's name.
    pub fn child(&self, node: Node, elem: &[u8]) -> crate::Result<Arc<Chan>> {
        let dir = self.name().strip_suffix(b"/").unwrap_or(self.name());
        let mut name = [0u8; NAME_LEN];
        let mut len = 0;
        for (slot, &b) in name.iter_mut().zip(dir.iter().chain(b"/").chain(elem)) {
            *slot = b;
            len += 1;
        }
        self.sibling(node, &name[..len])
    }

    /// A Chan for the union directory with these `members`, reached by
    /// `name`: a Chan of the first member, as [`Chan::again`] makes it, that
    /// holds them all, or a plain one when there is no second.  Panics when
    /// there is no first.
    pub fn of_union(members: Members, name: &[u8]) -> crate::Result<Arc<Chan>> {
        let head = Arc::clone(members[0].as_ref().expect("a union has a member"));
        if members[1].is_none() {
            return head.again(name);
        }
        let reading = Reading { next: Cursor::START, opened: [const { None }; NUNION] };
        let union = Union { members, reading: QLock::new(reading) };
        let union = Box::try_new(union).map_err(|_| ERR_NOMEM)?;
        Chan::make(head.place(), crate::dev::clone(&head)?, name, None, Some(union))
    }

    /// The Chan every constructor makes.  When there is no memory for it, the
    /// Chan that did not get its place drops and gives `private` back.
    fn make(
        place: Place,
        private: Private,
        name: &[u8],
        mode: Option<u64>,
        union: Option<Box<Union>>,
    ) -> crate::Result<Arc<Chan>> {
        let name_len = name.len().min(NAME_LEN);
        let mut buf = [0u8; NAME_LEN];
        buf[..name_len].copy_from_slice(&name[..name_len]);
        Arc::try_new(Chan {
            dev: place.dev,
            instance: place.instance,
            qid: place.qid,
            name: buf,
            name_len,
            state: IrqLock::new(
                "chan",
                State { offset: 0, mode, private, gone: false, claimed: false, transfers: 0 },
            ),
            reading: QLock::new(()),
            union,
        })
        .map_err(|_| ERR_NOMEM)
    }

    /// The index of the device that serves the Chan.
    pub fn dev(&self) -> usize {
        self.dev
    }

    /// The device's identity for the file.
    pub fn qid(&self) -> Qid {
        self.qid
    }

    /// The device, instance and qid of the file.
    pub fn place(&self) -> Place {
        Place { dev: self.dev, instance: self.instance, qid: self.qid }
    }

    /// The Chans of the members of the union directory the Chan was looked up
    /// as, or `None` when it is not one.
    pub fn members(&self) -> Option<&Members> {
        self.union.as_ref().map(|union| &union.members)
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

    /// Whether the mode the Chan was opened with allows a read, as an error
    /// when it does not: every mode but [`OWRITE`] does.  A Chan that is not
    /// open does not read.
    pub fn check_readable(&self) -> crate::Result<()> {
        match self.mode() {
            Some(mode) if mode & OPEN_MASK != OWRITE => Ok(()),
            _ => Err(ERR_BADUSE),
        }
    }

    /// Whether the mode the Chan was opened with allows a write, as an error
    /// when it does not: [`OWRITE`] and [`ORDWR`] do.  A Chan that is not open
    /// does not write.
    pub fn check_writable(&self) -> crate::Result<()> {
        match self.mode() {
            Some(mode) if matches!(mode & OPEN_MASK, OWRITE | ORDWR) => Ok(()),
            _ => Err(ERR_BADUSE),
        }
    }

    /// The permission bits, for one of owner, group and others, that say what the mode
    /// the Chan was opened with allows.
    pub fn access_bits(&self) -> u32 {
        let read = u32::from(self.check_readable().is_ok());
        let write = u32::from(self.check_writable().is_ok());
        read * 0o4 + write * 0o2
    }

    /// Whether an open with `mode` may be given this Chan, which is open
    /// already and keeps the mode it has, as an error when it may not.  That
    /// mode must allow the reads and writes asked for, and a write for
    /// [`OTRUNC`].  Any other flag is refused, and so is
    /// [`OEXEC`](crate::syscall::OEXEC): an exec asks the device for its reads
    /// itself, so it must not get a Chan that the kernel may have claimed as the
    /// connection to a file server.
    pub fn check_access(&self, mode: u64) -> crate::Result<()> {
        let access = mode & !OTRUNC;
        if access > ORDWR {
            return Err(ERR_BADARG);
        }
        if access != OWRITE {
            self.check_readable()?;
        }
        if mode != OREAD {
            self.check_writable()?;
        }
        Ok(())
    }

    /// Read into `buf` at the Chan's own offset and advance it by the number
    /// of bytes the device returned, one reader at a time.  This may sleep.
    pub(crate) fn read_next(&self, buf: &mut [u8]) -> crate::Result<usize> {
        self.check_readable()?;
        let advance =
            |n| self.state.with(|state| state.offset = state.offset.saturating_add(n as u64));
        let Some(union) = &self.union else {
            return self.reading.with_interruptible(|_| {
                let n = crate::dev::read(self, self.offset(), buf)?;
                advance(n);
                Ok(n)
            });
        };
        union.reading.with_interruptible(|reading| {
            let (n, next) = reading.read(reading.next, buf)?;
            reading.next = next;
            advance(n);
            Ok(n)
        })
    }

    /// Whether this is a file, and no directory, that a mounted server has.
    pub(crate) fn is_served(&self) -> bool {
        self.dev() == crate::dev::MOUNT && !self.qid().is_dir()
    }

    /// The lock the reads at the Chan's own offset take turns on.
    #[cfg(test)]
    pub(crate) fn turns(&self) -> &QLock<()> {
        &self.reading
    }

    /// Claim the Chan for the kernel, as the connection to a file server: from
    /// now on no process reads or writes it.  Fails while one does.
    pub(crate) fn claim(&self) -> crate::Result<()> {
        self.state.with(|state| {
            state.claimed |= state.transfers == 0;
            if state.claimed { Ok(()) } else { Err(ERR_INUSE) }
        })
    }

    /// Run `transfer`, a read or write of the Chan that a process asked for,
    /// unless the kernel has claimed the Chan.
    pub(crate) fn for_process<R>(
        &self,
        transfer: impl FnOnce() -> crate::Result<R>,
    ) -> crate::Result<R> {
        self.state.with(|state| {
            if state.claimed {
                return Err(ERR_CLAIMED);
            }
            state.transfers += 1;
            Ok(())
        })?;
        let result = transfer();
        self.state.with(|state| state.transfers -= 1);
        result
    }

    /// Read into `buf` at `offset`, leaving the Chan's own offset alone unless
    /// the Chan is a directory.  A directory reads only at its start or at the
    /// Chan's own offset, where a record starts, and takes its turn with the
    /// other reads, so the offset cannot move between the check and the read.
    /// The read takes the Chan's own offset, and the member a union reads next,
    /// to just past what it read, since a 9P server reads a directory only at 0
    /// or where the last read of the fid ended; one that fails moves nothing.
    /// This may sleep.
    pub(crate) fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        self.check_readable()?;
        let check = || {
            let aligned = offset == 0 || offset == self.offset();
            if aligned { Ok(()) } else { Err(crate::dev::ERR_BADARG) }
        };
        let read_on = |n: usize| {
            self.state.with(|state| state.offset = offset.saturating_add(n as u64));
        };
        match &self.union {
            Some(union) => union.reading.with_interruptible(|reading| {
                check()?;
                let from = if offset == 0 { Cursor::START } else { reading.next };
                let (n, next) = reading.read(from, buf)?;
                reading.next = next;
                read_on(n);
                Ok(n)
            }),
            None if self.qid.is_dir() => self.reading.with_interruptible(|_| {
                check()?;
                let n = crate::dev::read(self, offset, buf)?;
                read_on(n);
                Ok(n)
            }),
            None => crate::dev::read(self, offset, buf),
        }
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
    /// leave the offset inside a record, and a move to 0 takes a union back to
    /// its first member.  `to` must not sleep.
    pub(crate) fn seek(&self, to: impl Fn(u64) -> crate::Result<u64>) -> crate::Result<u64> {
        let step = || {
            self.state.with(|state| {
                state.offset = to(state.offset)?;
                Ok(state.offset)
            })
        };
        match &self.union {
            Some(union) => union.reading.with_interruptible(|reading| {
                let offset = step()?;
                if offset == 0 {
                    reading.next = Cursor::START;
                }
                Ok(offset)
            }),
            None if self.qid.is_dir() => self.reading.with_interruptible(|_| step()),
            None => step(),
        }
    }

    /// The mode the Chan was opened with, or `None` when it is not open.
    pub fn mode(&self) -> Option<u64> {
        self.state.with(|state| state.mode)
    }

    /// Mark the Chan open with `mode` and return whether it was not open
    /// before.  One that was keeps its own mode.
    pub(crate) fn set_open(&self, mode: u64) -> bool {
        self.state.with(|state| {
            let first = state.mode.is_none();
            state.mode.get_or_insert(mode);
            first
        })
    }

    /// Mark what the device keeps for the Chan as given back and return
    /// whether it was not before.
    pub(crate) fn set_gone(&self) -> bool {
        self.state.with(|state| !core::mem::replace(&mut state.gone, true))
    }

    /// Open the members of the union directory the Chan was looked up as, each
    /// through a Chan of its own, for the reads that follow.  A member that
    /// has no second Chan or does not open is passed over, but running out of
    /// memory for either fails, and so does an interruption.  This does nothing for
    /// a Chan that is not a union's.
    pub(crate) fn open_members(&self) -> crate::Result<()> {
        let Some(union) = &self.union else {
            return Ok(());
        };
        let mut opened = [const { None }; NUNION];
        for (slot, member) in opened.iter_mut().zip(union.members.iter().flatten()) {
            let again = member.again(member.name());
            *slot = match again.and_then(|chan| crate::dev::open(chan, OREAD)) {
                Err(err @ (ERR_NOMEM | ERR_INTERRUPTED)) => return Err(err),
                opened => opened.ok(),
            };
        }
        union.reading.with_interruptible(|reading| {
            core::mem::swap(&mut reading.opened, &mut opened);
            Ok(())
        })
    }

    /// What the device keeps for the Chan.
    pub(crate) fn private(&self) -> Private {
        self.state.with(|state| state.private.clone())
    }

    /// Set what the device keeps for the Chan.  What it replaces drops here and
    /// is not given back to the device, so this is not for a Chan whose state
    /// the device wants back, such as a fid.
    pub(crate) fn set_private(&self, private: Private) {
        let left = self.state.with(|state| core::mem::replace(&mut state.private, private));
        drop(left);
    }
}

/// The last reference to a Chan gives back what its device keeps for it, unless
/// a remove has.  The drop must happen with no lock held and interrupts
/// enabled, because that may sleep.
impl Drop for Chan {
    fn drop(&mut self) {
        if self.set_gone() {
            crate::dev::give_back(self);
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use core::cell::Cell;
    use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

    use alloc::{format, string::String, sync::Arc};

    use super::{Box, Chan, ERR_BADUSE, Node, ORDWR, OREAD, OWRITE, Private, QTDIR, Qid};
    use crate::dev::{self, Dev};

    impl Chan {
        /// A Chan, not open and with no state, of the first tree of `dev` for a
        /// qid the test makes up.
        pub(crate) fn new(dev: usize, qid: Qid, name: &[u8]) -> crate::Result<Arc<Chan>> {
            Chan::root(dev, 0, Node::from(qid), name)
        }
    }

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

    /// The states the counting device has made and been given back, by the call
    /// that did it.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub(crate) struct Calls {
        pub(crate) attached: usize,
        pub(crate) walked: usize,
        pub(crate) cloned: usize,
        pub(crate) created: usize,
        pub(crate) released: usize,
        pub(crate) closed: usize,
        pub(crate) removed: usize,
    }

    /// What must not happen to the counting device: a call with interrupts
    /// masked, one on a Chan with no state, one on a Chan whose state has
    /// been given back, and a directory read out of turn.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    struct Faults {
        masked: usize,
        stateless: usize,
        stale: usize,
        misplaced: usize,
    }

    /// The most states of the counting device that are out at once.
    const LIVE_MAX: usize = 512;

    /// The book the counting device keeps of its states, one for each thread
    /// so that tests do not share it, and in cells so that it allocates nothing.
    /// A state that is out has a slot in `live`, and the end of the last read
    /// with it is in the same slot of `ends`.
    struct Ledger {
        next: Cell<u64>,
        first: Cell<u64>,
        live: [Cell<u64>; LIVE_MAX],
        ends: [Cell<u64>; LIVE_MAX],
        calls: Cell<Calls>,
        faults: Cell<Faults>,
    }

    std::thread_local! {
        static LEDGER: Ledger = const {
            Ledger {
                next: Cell::new(1),
                first: Cell::new(1),
                live: [const { Cell::new(0) }; LIVE_MAX],
                ends: [const { Cell::new(0) }; LIVE_MAX],
                calls: Cell::new(Calls {
                    attached: 0, walked: 0, cloned: 0, created: 0, released: 0, closed: 0, removed: 0,
                }),
                faults: Cell::new(Faults { masked: 0, stateless: 0, stale: 0, misplaced: 0 }),
            }
        };
    }

    impl Ledger {
        fn count(&self, count: impl FnOnce(&mut Calls)) {
            let mut calls = self.calls.get();
            count(&mut calls);
            self.calls.set(calls);
        }

        fn fault(&self, fault: impl FnOnce(&mut Faults)) {
            let mut faults = self.faults.get();
            fault(&mut faults);
            self.faults.set(faults);
        }

        /// Note a call to the device, which must come with interrupts enabled.
        fn called(&self) {
            if !crate::arch::islo() {
                self.fault(|faults| faults.masked += 1);
            }
        }

        /// The slot of the state of `chan`, noting a fault when it has none that
        /// is out.  A state from before the book was opened is no fault.
        fn slot(&self, chan: &Chan) -> Option<usize> {
            let Private::Counted(number) = chan.private() else {
                self.fault(|faults| faults.stateless += 1);
                return None;
            };
            let slot = self.live.iter().position(|slot| slot.get() == number);
            if slot.is_none() && number >= self.first.get() {
                self.fault(|faults| faults.stale += 1);
            }
            slot
        }
    }

    /// Note a call on `chan`.
    fn used(chan: &Chan) {
        LEDGER.with(|ledger| {
            ledger.called();
            ledger.slot(chan);
        });
    }

    /// Make a state, counted by `count`.
    fn made(count: impl FnOnce(&mut Calls)) -> Private {
        LEDGER.with(|ledger| {
            ledger.called();
            ledger.count(count);
            let number = ledger.next.replace(ledger.next.get() + 1);
            let slot = ledger.live.iter().position(|slot| slot.get() == 0).expect("a free slot");
            ledger.live[slot].set(number);
            ledger.ends[slot].set(0);
            Private::Counted(number)
        })
    }

    /// Take the state of `chan` back, counted by `count`.
    fn taken_back(chan: &Chan, count: impl FnOnce(&mut Calls)) {
        LEDGER.with(|ledger| {
            ledger.called();
            if let Some(slot) = ledger.slot(chan) {
                ledger.live[slot].set(0);
                ledger.count(count);
            }
        });
    }

    /// Run `read`, a read of the directory `chan` at `offset`, as a strict 9P
    /// server does: only at the start or where the last read with the same state
    /// ended.  A Chan with no state reads anywhere.
    fn read_in_turn(
        chan: &Chan,
        offset: u64,
        read: impl FnOnce() -> crate::Result<usize>,
    ) -> crate::Result<usize> {
        LEDGER.with(|ledger| {
            ledger.called();
            let end = ledger.slot(chan).map(|slot| &ledger.ends[slot]);
            if end.is_some_and(|end| offset != 0 && offset != end.get()) {
                ledger.fault(|faults| faults.misplaced += 1);
                return Err("bad offset in directory read");
            }
            let n = read()?;
            if let Some(end) = end {
                end.set(offset + n as u64);
            }
            Ok(n)
        })
    }

    /// What the counting device has done since the book was opened.
    pub(crate) fn calls() -> Calls {
        LEDGER.with(|ledger| ledger.calls.get())
    }

    /// The number of states that are out.
    pub(crate) fn live() -> usize {
        LEDGER.with(|ledger| ledger.live.iter().filter(|slot| slot.get() != 0).count())
    }

    /// Run `f` and check that every state the counting device made in it was
    /// given back exactly once, that every Chan it was called with had one,
    /// that no directory was read out of turn, and that no call came with
    /// interrupts masked.
    pub(crate) fn accounted(f: impl FnOnce()) -> Calls {
        LEDGER.with(|ledger| {
            ledger.first.set(ledger.next.get());
            ledger.live.iter().for_each(|slot| slot.set(0));
            ledger.calls.set(Calls::default());
            ledger.faults.set(Faults::default());
        });
        f();
        assert_eq!(LEDGER.with(|ledger| ledger.faults.get()), Faults::default());
        assert_eq!(live(), 0, "states were left: {:?}", calls());
        calls()
    }

    /// The root of a new tree of the counting device, as a mount of a second
    /// server makes one.
    pub(crate) fn new_tree(name: &[u8]) -> Arc<Chan> {
        let node = Node { qid: root_qid(), private: made(|calls| calls.attached += 1) };
        Chan::root(dev::COUNTING, dev::new_instance(), node, name).expect("there is memory")
    }

    /// A device that numbers the states it makes and keeps a book of them, as
    /// [`accounted`] checks.  It counts the closes it runs and never fails one,
    /// takes at most [`WRITE_MAX`] bytes of a write, and refuses one that starts
    /// with `!`.  Its directories open for reading, except at the qid paths
    /// [`SEALED`] and [`STARVED`], and list two files named by [`child_names`],
    /// to reads that go on from one another.  Each of them
    /// holds the directories `d0`, `d1` and so on and the files `f0`, `f1` and
    /// so on, whose qid paths are the numbers.  A create of `new` works and of
    /// any other name fails once the Chan is made.
    pub struct Counting;

    /// The qid path of the file whose clone fails.
    pub(crate) const LONE: u64 = 996;

    /// The qid path of the file whose remove fails.
    pub(crate) const KEPT: u64 = 995;

    /// The qid path of the directory whose open runs out of memory.
    pub(crate) const STARVED: u64 = 993;

    /// The qid path of a file that was created.
    const CREATED: u64 = 994;

    /// The qid of the counting device's root.
    fn root_qid() -> Qid {
        Qid { ty: QTDIR, ..qid(1000) }
    }

    /// The qid of the file `elem` of any directory.
    fn named(elem: &[u8]) -> Option<Qid> {
        let (kind, number) = core::str::from_utf8(elem).ok()?.split_at_checked(1)?;
        let ty = match kind {
            "d" => QTDIR,
            "f" => 0,
            _ => return None,
        };
        Some(Qid { ty, ..qid(number.parse().ok()?) })
    }

    /// The qid path of the directory the counting device does not open.
    pub(crate) const SEALED: u64 = 999;

    /// The qid path of the file that stands for another: its open gives an open
    /// Chan of [`ALIASED`].
    const ALIAS: u64 = 998;
    const ALIASED: u64 = 997;

    /// The qid of the counting device's file at `path`.
    fn qid(path: u64) -> Qid {
        Qid { path, version: 0, ty: 0 }
    }

    static OPENS: AtomicUsize = AtomicUsize::new(0);

    /// The number of opens the counting device has run so far.
    pub(crate) fn opens() -> usize {
        OPENS.load(Ordering::Relaxed)
    }

    /// The names of the files in the counting device's directory `path`.
    pub(crate) fn child_names(path: u64) -> [String; 2] {
        [format!("a{path}"), format!("b{path}")]
    }

    impl Dev for Counting {
        fn owner(&self, _qid: Qid) -> dev::Owner {
            dev::Owner::Server
        }

        fn perm(&self, qid: Qid) -> crate::Result<u32> {
            Ok(if qid.is_dir() { 0o555 } else { 0o666 })
        }

        fn attach(&self, _spec: &[u8]) -> crate::Result<Node> {
            Ok(Node { qid: root_qid(), private: made(|calls| calls.attached += 1) })
        }

        fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
            used(dir);
            let qid = named(elem).ok_or(dev::ERR_NOENT)?;
            Ok(Node { qid, private: made(|calls| calls.walked += 1) })
        }

        fn clone(&self, chan: &Chan) -> crate::Result<Private> {
            used(chan);
            if chan.qid().path == LONE {
                return Err(dev::ERR_PERM);
            }
            Ok(made(|calls| calls.cloned += 1))
        }

        fn release(&self, chan: &Chan) {
            taken_back(chan, |calls| calls.released += 1);
        }

        fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
            used(chan);
            dev::record_of(dev::COUNTING, chan.qid(), "counted").encode(buf)
        }

        fn create(
            &self,
            dir: &Chan,
            name: &[u8],
            _mode: u64,
            _perm: u32,
        ) -> crate::Result<Arc<Chan>> {
            used(dir);
            let private = made(|calls| calls.created += 1);
            let chan = dir.child(Node { qid: qid(CREATED), private }, name)?;
            if name == b"new" { Ok(chan) } else { Err(dev::ERR_PERM) }
        }

        fn remove(&self, chan: &Chan) -> crate::Result<()> {
            taken_back(chan, |calls| calls.removed += 1);
            if chan.qid().path == KEPT { Err(dev::ERR_PERM) } else { Ok(()) }
        }

        fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
            used(&chan);
            if chan.qid().path == ALIAS {
                if mode != OREAD {
                    return Err(dev::ERR_BADARG);
                }
                return Chan::new_open(dev::COUNTING, qid(ALIASED), b"aliased", ORDWR);
            }
            if !chan.qid().is_dir() || chan.qid().path == SEALED {
                return Err(dev::ERR_UNSUPPORTED);
            }
            if chan.qid().path == STARVED {
                return Err(dev::ERR_NOMEM);
            }
            OPENS.fetch_add(1, Ordering::Relaxed);
            dev::open_directory(mode)?;
            Ok(chan)
        }

        fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
            let names = child_names(chan.qid().path);
            let children = names.each_ref().map(|name| (Qid { ty: 0, ..chan.qid() }, &name[..]));
            read_in_turn(chan, offset, || dev::read_records(dev::COUNTING, offset, buf, &children))
        }

        fn close(&self, chan: &Chan) -> crate::Result<()> {
            taken_back(chan, |calls| calls.closed += 1);
            CLOSES.fetch_add(1, Ordering::Relaxed);
            if !crate::arch::islo() {
                MASKED_CLOSES.fetch_add(1, Ordering::Relaxed);
            }
            Ok(())
        }

        fn write(&self, chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
            used(chan);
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
        let chan =
            Chan::new_open(dev::COUNTING, qid(1), b"counted", OREAD).expect("there is memory");
        let second = Arc::clone(&chan);
        let third = Arc::clone(&chan);
        assert_eq!(closes(), before);
        drop(second);
        drop(third);
        assert_eq!(closes(), before);
        drop(chan);
        assert_eq!(closes(), before + 1);
    }

    /// A Chan that was only walked to does not read or write, by any way in, and
    /// drops without its device's close, also when an open of it failed.
    #[test]
    fn a_chan_that_is_not_open_does_nothing() {
        let _lock = crate::proc::lock_for_test();
        let before = closes();
        let dir = Qid { ty: QTDIR, ..qid(1) };
        let members = |n| {
            let mut members = [const { None }; crate::namespace::NUNION];
            members[..n].fill_with(|| {
                Some(Chan::new(dev::COUNTING, dir, b"member").expect("there is memory"))
            });
            members
        };
        for chan in [
            Chan::new(dev::COUNTING, qid(1), b"file").expect("there is memory"),
            Chan::new(dev::COUNTING, dir, b"dir").expect("there is memory"),
            Chan::of_union(members(1), b"one").expect("there is memory"),
            Chan::of_union(members(2), b"two").expect("there is memory"),
        ] {
            let mut buf = [0u8; 100];
            assert_eq!(chan.mode(), None);
            assert_eq!(chan.read_next(&mut buf), Err(ERR_BADUSE));
            assert_eq!(chan.read_at(0, &mut buf), Err(ERR_BADUSE));
            assert_eq!(dev::read(&chan, 0, &mut buf), Err(ERR_BADUSE));
            assert_eq!(chan.write_next(b"x"), Err(ERR_BADUSE));
            assert_eq!(dev::write(&chan, 0, b"x"), Err(ERR_BADUSE));
            assert!(dev::open(chan, OWRITE).is_err());
        }
        assert_eq!(closes(), before);
    }

    /// The Chan an open gives back is the one to use: one the device had open
    /// already keeps the mode it has, and closes once, while the one that was
    /// walked to does not close.
    #[test]
    fn an_open_may_give_another_chan() {
        let _lock = crate::proc::lock_for_test();
        let before = closes();
        let walked = Chan::new(dev::COUNTING, qid(ALIAS), b"alias").expect("there is memory");
        let opened = dev::open(Arc::clone(&walked), OREAD).expect("the alias opens");
        assert_eq!((opened.qid(), opened.mode()), (qid(ALIASED), Some(ORDWR)));
        drop(walked);
        assert_eq!(closes(), before);
        drop(opened);
        assert_eq!(closes(), before + 1);
    }

    /// An open is given a shared Chan only for what the Chan's own mode allows,
    /// whatever flags are kept in that mode.  A truncation counts as a write.
    #[test]
    fn a_shared_chan_gives_no_more_than_its_mode() {
        use super::{ERR_BADARG, OTRUNC};
        use crate::syscall::{OEXEC, ORCLOSE};

        let _lock = crate::proc::lock_for_test();
        let asked = [OREAD, OWRITE, ORDWR, OREAD | OTRUNC, OWRITE | OTRUNC, ORDWR | OTRUNC];
        for (mode, allowed) in [
            (OREAD, [true, false, false, false, false, false]),
            (OEXEC, [true, false, false, false, false, false]),
            (OWRITE | ORCLOSE, [false, true, false, false, true, false]),
            (ORDWR | OTRUNC, [true; 6]),
        ] {
            let chan = Chan::new_open(dev::COUNTING, qid(1), b"file", mode).expect("it is made");
            assert_eq!(asked.map(|asked| chan.check_access(asked).is_ok()), allowed);
            for refused in [OEXEC, OREAD | ORCLOSE, 128] {
                assert_eq!(chan.check_access(refused), Err(ERR_BADARG));
            }
        }
        let walked = Chan::new(dev::COUNTING, qid(1), b"file").expect("it is made");
        assert!(asked.iter().all(|&asked| walked.check_access(asked) == Err(ERR_BADUSE)));
    }

    /// The name of a child is below the directory's, and cut at the limit.
    #[test]
    fn a_child_is_named_below_its_directory() {
        for (dir, name) in [(&b"/"[..], &b"/x"[..]), (b"/env", b"/env/x"), (b"#e", b"#e/x")] {
            let dir = Chan::new(dev::COUNTING, qid(1), dir).expect("there is memory");
            assert_eq!(dir.child(Node::from(qid(2)), b"x").expect("there is memory").name(), name);
        }
        let dir =
            Chan::new(dev::COUNTING, qid(1), &[b'a'; super::NAME_LEN]).expect("there is memory");
        assert_eq!(
            dir.child(Node::from(qid(2)), b"x").expect("there is memory").name(),
            dir.name()
        );
    }

    /// A write at the Chan's own offset goes where the last one ended: the
    /// offset advances by what the device took, whether that is all of the
    /// buffer, part of it, or none of it.  A seek sees the same offset, and
    /// one that fails leaves it alone.
    #[test]
    fn writes_and_seeks_move_the_offset() {
        let _lock = crate::proc::lock_for_test();
        let chan =
            Chan::new_open(dev::COUNTING, qid(1), b"counted", OWRITE).expect("there is memory");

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

    /// A plain Chan pays one pointer for unions, whose state is in a box of
    /// its own: far less than the arrays of the members would take.
    #[test]
    fn a_plain_chan_pays_a_pointer_for_unions() {
        use super::{IrqLock, NAME_LEN, QLock, State, Union};
        use core::mem::size_of;

        assert_eq!(size_of::<Option<Box<Union>>>(), size_of::<usize>());
        let plain = 2 * size_of::<usize>() + size_of::<u64>() + size_of::<Qid>() + NAME_LEN;
        let locks = size_of::<IrqLock<State>>() + size_of::<QLock<()>>();
        assert_eq!(size_of::<Chan>(), plain + locks + size_of::<usize>());
    }

    /// Two processes that read one union at once get each record once, in
    /// order between them, wherever the second cuts into the first: it reads
    /// in full, or waits for its turn and reads after.  It is unwound when it
    /// has read or where it switched out, and in that case its next read takes
    /// up the place it kept in the queue.
    #[test]
    fn two_readers_of_a_union_share_its_records() {
        use crate::proc::{State, kproc, reset_for_test, with_table};
        use core::cell::RefCell;
        use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
        use std::{rc::Rc, vec::Vec};

        struct SwitchedOut;

        let run = |pid| {
            with_table(|table| {
                let idx = table.slot_of(pid).expect("the process has a slot");
                table.procs[idx].state = State::Running;
            });
            crate::mach::mach().current.store(pid, Ordering::Relaxed);
        };
        let read = |chan: &Chan| {
            let mut buf = [0u8; 70];
            let n = chan.read_next(&mut buf).expect("the union reads");
            (n > 0).then(|| String::from(ninep::Stat::decode(&buf[..n]).expect("a record").name))
        };

        let _lock = crate::proc::lock_for_test();
        let (mut waited, mut read_at_once) = (false, false);
        for after in 0.. {
            reset_for_test();
            let (a, b) = (kproc("a", |_| {}, 0), kproc("b", |_| {}, 0));
            run(a);
            let member = |path| {
                let qid = Qid { path, version: 0, ty: super::QTDIR };
                Some(Chan::new(dev::COUNTING, qid, b"member").expect("there is memory"))
            };
            let mut members = [const { None }; crate::namespace::NUNION];
            (members[0], members[1]) = (member(1), member(2));
            let union =
                dev::open(Chan::of_union(members, b"/bin").expect("there is memory"), OREAD)
                    .expect("it opens");

            let second = Rc::new(RefCell::new(None));
            let (sink, shared) = (Rc::clone(&second), Arc::clone(&union));
            let other = move || {
                run(b);
                let switched_out = || resume_unwind(Box::new(SwitchedOut));
                let unwound = catch_unwind(AssertUnwindSafe(|| {
                    crate::arch::preempt_after(usize::MAX, switched_out, || {
                        *sink.borrow_mut() = read(&shared);
                    })
                }));
                let payload = unwound.err().expect("the second reader is unwound");
                assert!(payload.is::<SwitchedOut>(), "the second reader panicked");
                crate::arch::splx(crate::arch::IntrStatus::Enabled);
                crate::mach::mach().current.store(a, Ordering::Relaxed);
            };
            let (first, cut) = crate::arch::preempt_after(after, other, || read(&union));
            let mut names = Vec::from([first.expect("the first reader's record")]);
            match second.take() {
                Some(name) => {
                    read_at_once |= cut;
                    names.push(name);
                }
                None => {
                    waited = true;
                    run(b);
                    names.extend(read(&union));
                }
            }
            names.sort();
            assert_eq!(names, ["a1", "b1"]);
            run(a);
            assert_eq!([read(&union), read(&union)], [Some("a2".into()), Some("b2".into())]);
            assert_eq!(read(&union), None);
            if !cut {
                break;
            }
        }
        assert!(waited && read_at_once, "the second reader did not cut in everywhere");
        reset_for_test();
    }
}
