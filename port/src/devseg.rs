//! The segment device `#g`: Plan 9's `segment(3)`, named memory that programs
//! share.
//!
//! A directory made here is a segment, with two files.  `ctl` takes the message
//! `size 65536` once, which makes the memory, all zero, and then reads as that
//! message with the size rounded up to whole pages.  `data` is the memory: a
//! program opens it and attaches it with `segattach`, to read, or to read and write
//! when it is open for both.  Its length is the size.  It opens only after there is a
//! size.
//!
//! A remove of the directory takes the name away.  Those who have the memory attached
//! keep it, and it is freed when the last of them has let go.  With `ORCLOSE` the last
//! close of what the create gave removes the directory.
//!
//! Where r9 differs from Plan 9: the address is the kernel's to choose and may differ
//! between programs; `segattach` takes a descriptor and not a name, so the name space
//! decides what a program can reach; and `data` can't be read or written as a file.

use core::sync::atomic::{AtomicU64, Ordering};

use alloc::sync::Arc;

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{
    self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, ERR_UNSUPPORTED, Name, Owner, Text,
};
use crate::lock::IrqLock;
use crate::shared::Shared;
use crate::syscall::{OEXCL, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE};

/// The most segments with a name.
pub const NSEG: usize = 64;

/// How many of them only the host's owner can make.
const KEPT: usize = 8;

/// The error for making a segment when there are [`NSEG`].
pub const ERR_FULL: &str = "too many segments";

/// The error for the use of a segment that has no size yet.
pub const ERR_NOSIZE: &str = "segment not yet allocated";

/// The largest segment.  The list of its pages is in the kernel's heap, which is small.
const MAX_SIZE: usize = 64 * 1024 * 1024;

/// The error for a size over [`MAX_SIZE`].
pub const ERR_BIG: &str = "segment too large";

/// The error for a second size.
pub const ERR_SIZED: &str = "segment already allocated";

/// The error for a write to `ctl` that is no message it knows.
pub const ERR_BADCTL: &str = "bad segment control message";

/// The bits of a qid path below the segment's number, which hold the [`File`].
const FILE_BITS: u32 = 2;

/// The most bytes `ctl` reads as.
const LINE_MAX: usize = "size \n".len() + 20;

/// The number the next segment takes.  The root has 0.
static NEXT_NUMBER: AtomicU64 = AtomicU64::new(1);

/// The device of segments.
pub struct Segments;

/// What there is for each segment, by the low bits of its qid path.
#[derive(Clone, Copy, PartialEq)]
enum File {
    Dir = 0,
    Ctl = 1,
    Data = 2,
}

/// The files of a segment's directory and their names.
const FILES: [(File, &str); 2] = [(File::Ctl, "ctl"), (File::Data, "data")];

/// A segment with a name, and its memory once it has a size.
struct Named {
    number: u64,
    name: Name,
    owner: Owner,
    /// Who may do what with its files, as whoever made it said.
    perm: u32,
    memory: Option<Arc<Shared>>,
}

impl dev::Made for Named {
    fn name(&self) -> &Name {
        &self.name
    }

    fn owner(&self) -> Owner {
        self.owner
    }
}

/// The segments that have a name.  What is removed drops after the hold, since
/// freeing the pages takes long.
static SEGMENTS: IrqLock<[Option<Named>; NSEG]> = IrqLock::new("segments", [const { None }; NSEG]);

fn qid_of(number: u64, file: File) -> Qid {
    let ty = if file == File::Dir { QTDIR } else { 0 };
    Qid { path: number << FILE_BITS | file as u64, version: 0, ty }
}

/// The qid of the device's root, the directory of the segments.
pub fn root_qid() -> Qid {
    qid_of(0, File::Dir)
}

/// The number of the segment and the file `chan` names.
fn file_of(chan: &Chan) -> (u64, File) {
    let path = chan.qid().path;
    let bits = path & ((1 << FILE_BITS) - 1);
    let file = FILES.iter().find(|(file, _)| *file as u64 == bits).map_or(File::Dir, |f| f.0);
    (path >> FILE_BITS, file)
}

/// Run `f` with the segment `number`, under the table's lock, or fail when it has been
/// removed.
fn with_segment<R>(
    number: u64,
    f: impl FnOnce(&mut Named) -> crate::Result<R>,
) -> crate::Result<R> {
    SEGMENTS.with(|segments| {
        f(segments.iter_mut().flatten().find(|seg| seg.number == number).ok_or(ERR_NOENT)?)
    })
}

/// The memory of the segment `number`.
fn memory_of(number: u64) -> crate::Result<Arc<Shared>> {
    with_segment(number, |seg| seg.memory.clone().ok_or(ERR_NOSIZE))
}

/// The length of a file of the segment `number`.
fn file_len(number: u64, file: File) -> u64 {
    match file {
        File::Data => memory_of(number).map_or(0, |memory| memory.size() as u64),
        _ => 0,
    }
}

/// The size a message gives, or an error when it is no such message.
fn size_in(message: &[u8]) -> crate::Result<usize> {
    let text = core::str::from_utf8(message).map_err(|_| ERR_BADCTL)?;
    let mut words = text.split_ascii_whitespace();
    match (words.next(), words.next().map(str::parse), words.next()) {
        (Some("size"), Some(Ok(size)), None) if size > 0 => Ok(size),
        _ => Err(ERR_BADCTL),
    }
}

impl Dev for Segments {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(ERR_BADSPEC) }
    }

    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        if dir.qid() == root_qid() {
            let is_it = |seg: &&Named| seg.name.as_str().as_bytes() == elem;
            let number = SEGMENTS
                .with(|segments| segments.iter().flatten().find(is_it).map(|seg| seg.number));
            return Ok(qid_of(number.ok_or(ERR_NOENT)?, File::Dir).into());
        }
        let (number, _) = file_of(dir);
        with_segment(number, |_| Ok(()))?;
        let found = FILES.iter().find(|(_, name)| name.as_bytes() == elem);
        found.map(|(file, _)| qid_of(number, *file).into()).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid() == root_qid() {
            let name = core::str::from_utf8(crate::devroot::last_component(chan.name()));
            let name = name.map_err(|_| ERR_NOENT)?;
            return dev::record_of(dev::SEGMENT, chan.qid(), name).encode(buf);
        }
        let (number, file) = file_of(chan);
        let dir = with_segment(number, |seg| Ok(seg.name))?;
        let name = FILES.iter().find(|(other, _)| *other == file).map_or(dir.as_str(), |f| f.1);
        dev::record_with_len(dev::SEGMENT, chan.qid(), name, file_len(number, file)).encode(buf)
    }

    fn owner(&self, qid: Qid) -> Owner {
        with_segment(qid.path >> FILE_BITS, |seg| Ok(seg.owner)).unwrap_or(Owner::Host)
    }

    /// Segments are made in the root.
    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        Ok(match qid {
            _ if qid == root_qid() => 0o777,
            _ if qid.is_dir() => 0o555,
            _ => with_segment(qid.path >> FILE_BITS, |seg| Ok(seg.perm))?,
        })
    }

    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if chan.qid() == root_qid() {
            dev::open_directory(mode)?;
            return Ok(chan);
        }
        let (number, file) = file_of(&chan);
        match (file, mode & !OTRUNC) {
            (File::Dir, _) => {
                with_segment(number, |_| Ok(()))?;
                dev::open_directory(mode)?;
            }
            (File::Ctl, OREAD | OWRITE | ORDWR) => with_segment(number, |_| Ok(()))?,
            (File::Data, OREAD | ORDWR) => drop(memory_of(number)?),
            _ => return Err(ERR_BADARG),
        }
        Ok(chan)
    }

    fn is_made(&self, qid: Qid) -> bool {
        qid.is_dir() && qid != root_qid()
    }

    /// Make a segment, a directory in the root.
    fn create(&self, dir: &Chan, name: &[u8], mode: u64, perm: u32) -> crate::Result<Arc<Chan>> {
        let (mode, is_exclusive) = (mode & !OEXCL, mode & OEXCL != 0);
        if dir.qid() != root_qid() || mode & !ORCLOSE != OREAD || perm & ninep::DMDIR == 0 {
            return Err(ERR_BADARG);
        }
        let number = NEXT_NUMBER.fetch_add(1, Ordering::Relaxed);
        let named = Named {
            number,
            name: Name::new(name)?,
            owner: Owner::of_new(),
            perm: perm & 0o666,
            memory: None,
        };
        let chan = dir.child(Node::from(qid_of(number, File::Dir)), name)?;
        let places = crate::proc::places(NSEG, KEPT);
        let replaced = SEGMENTS
            .with(|segments| dev::put_made(segments, places, named, ERR_FULL, is_exclusive))?;
        drop(replaced);
        Ok(chan)
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if chan.mode().is_some_and(|mode| mode & ORCLOSE != 0) {
            let _ = self.remove(chan);
        }
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid() == root_qid() {
            let dir = |slot: usize| {
                let named = |seg: &Named| (qid_of(seg.number, File::Dir), seg.name, 0);
                SEGMENTS.with(|segments| segments[slot].as_ref().map(named))
            };
            let children = (0..NSEG).filter_map(dir);
            return dev::read_records_with_len(dev::SEGMENT, offset, buf, children);
        }
        let (number, file) = file_of(chan);
        match file {
            File::Dir => {
                with_segment(number, |_| Ok(()))?;
                let files =
                    FILES.map(|(file, name)| (qid_of(number, file), name, file_len(number, file)));
                dev::read_records_with_len(dev::SEGMENT, offset, buf, files.into_iter())
            }
            File::Ctl => {
                let size = memory_of(number)?.size();
                Ok(Text::<LINE_MAX>::format(format_args!("size {size}\n")).read_at(offset, buf))
            }
            File::Data => Err(ERR_UNSUPPORTED),
        }
    }

    /// Give the segment the size in `buf`.  The memory is made before the hold, and
    /// that of a write that comes second is freed after it.
    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        let (number, file) = file_of(chan);
        if file != File::Ctl {
            return Err(ERR_UNSUPPORTED);
        }
        let size = size_in(buf)?;
        with_segment(number, |seg| if seg.memory.is_some() { Err(ERR_SIZED) } else { Ok(()) })?;
        if size > MAX_SIZE {
            return Err(ERR_BIG);
        }
        let memory = crate::proc::with_room(|| Shared::new(size))?;
        with_segment(number, |seg| {
            if seg.memory.is_some() {
                return Err(ERR_SIZED);
            }
            seg.memory = Some(Arc::clone(&memory));
            Ok(buf.len())
        })
    }

    fn remove(&self, chan: &Chan) -> crate::Result<()> {
        let (number, file) = file_of(chan);
        if file != File::Dir || number == 0 {
            return Err(ERR_UNSUPPORTED);
        }
        let removed = SEGMENTS.with(|segments| {
            segments.iter_mut().find_map(|slot| slot.take_if(|seg| seg.number == number))
        });
        removed.map(drop).ok_or(ERR_NOENT)
    }

    fn memory(&self, chan: &Arc<Chan>) -> crate::Result<Arc<Shared>> {
        match file_of(chan) {
            (number, File::Data) => memory_of(number),
            _ => Err(ERR_UNSUPPORTED),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::MutexGuard;
    use std::vec::Vec;

    use super::*;
    use crate::arch::{test_aspace_number, test_loaded_aspace};
    use crate::dev::ERR_PERM;
    use crate::dev::{ERR_BADADDR, ERR_BADUSE, ERR_EXISTS, ERR_NOMEM};
    use crate::proc::{
        ERR_ATTACHED, MAX_ATTACHED, attach, current_aspace, detach, lock_for_test, reset_for_test,
        rfork, run_for_test, set_segments_for_test, with_layout,
    };
    use crate::segment::{Kind, Perms, Segment, USTACK_SIZE, USTKTOP};
    use crate::syscall::{OEXEC, RFPROC};
    use crate::testalloc::with_allocations;
    use crate::testspace::{pages, shared_pages, usage, with_free_pages};

    /// A process, running, with a data segment and a stack, and no named segment.
    fn setup() -> MutexGuard<'static, ()> {
        let guard = lock_for_test();
        reset_for_test();
        clear();
        run_for_test("maker");
        let mut segments = crate::segment::Segments::new();
        let stack = USTKTOP - USTACK_SIZE;
        for (kind, base, top) in [(Kind::Bss, 0x2_0000, 0x2_0000), (Kind::Stack, stack, USTKTOP)] {
            segments.push(Segment::new(kind, base, top, Perms::of(kind))).expect("it fits");
        }
        set_segments_for_test(segments);
        guard
    }

    /// Remove every segment.
    fn clear() {
        let left = SEGMENTS.with(|segments| segments.each_mut().map(Option::take));
        drop(left);
    }

    fn walk(path: &str) -> crate::Result<Arc<Chan>> {
        let mut chan = Chan::new(dev::SEGMENT, root_qid(), b"#g").expect("there is memory");
        for elem in path.split('/').filter(|elem| !elem.is_empty()) {
            let name = [chan.name(), b"/", elem.as_bytes()].concat();
            chan = dev::walk(&chan, elem.as_bytes(), &name)?;
        }
        Ok(chan)
    }

    fn open(path: &str, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::open(walk(path)?, mode)
    }

    fn make(name: &str, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::create(&*walk("")?, name.as_bytes(), mode, ninep::DMDIR | 0o600)
    }

    fn control(name: &str, message: &str) -> crate::Result<usize> {
        let ctl = open(&std::format!("{name}/ctl"), OWRITE)?;
        dev::write(&ctl, 0, message.as_bytes())
    }

    fn memory(name: &str) -> Arc<Shared> {
        dev::memory(&open(&std::format!("{name}/data"), ORDWR).expect("it opens")).expect("memory")
    }

    /// The segment of the running process that holds `addr`.
    fn segment_at(addr: usize) -> Option<Segment> {
        with_layout(|layout| layout.find(addr).copied())
    }

    /// The pages the running process has at `base`, and whether it can write them.
    fn mapped(base: usize) -> (usize, bool) {
        let space = pages(test_aspace_number(current_aspace().expect("a space")));
        let from: Vec<_> = space.range(base..).collect();
        (from.len(), from.iter().all(|(_, page)| page.perms.write))
    }

    #[test]
    fn a_segment_has_a_size_once() {
        let _guard = setup();
        make("one", OREAD).expect("it is made");
        assert_eq!(make("one", OREAD).err(), Some(ERR_EXISTS));
        assert_eq!(open("one/data", ORDWR).err(), Some(ERR_NOSIZE));
        assert_eq!(dev::read(&*open("one/ctl", OREAD).unwrap(), 0, &mut [0; 9]), Err(ERR_NOSIZE));
        for message in
            ["", "size", "size 0", "size -1", "size 1 2", "va 1", "size 99999999999999999999"]
        {
            assert_eq!(control("one", message), Err(ERR_BADCTL));
        }
        for message in ["size 18446744073709551615", "size 67108865"] {
            assert_eq!(control("one", message), Err(ERR_BIG));
        }
        assert_eq!(control("one", "size 4097\n"), Ok(10));
        assert_eq!(control("one", "size 1"), Err(ERR_SIZED));
        assert_eq!(shared_pages(), 2);
        let mut line = [0; 32];
        assert_eq!(dev::read(&*open("one/ctl", OREAD).unwrap(), 0, &mut line), Ok(10));
        assert_eq!(&line[..10], b"size 8192\n");
        let mut record = [0; 256];
        let n = dev::stat(&*walk("one/data").unwrap(), &mut record).expect("a record");
        assert_eq!(ninep::Stat::decode(&record[..n]).expect("it decodes").length, 8192);
        assert_eq!(open("one/data", OWRITE).err(), Some(ERR_BADARG));
        assert_eq!(open("one/data", OEXEC).err(), Some(ERR_PERM));
        dev::remove(walk("one").unwrap()).expect("it goes");
        assert_eq!((walk("one").err(), shared_pages()), (Some(ERR_NOENT), 0));
    }

    /// Without the pages or the heap for all of it a segment keeps no memory.
    #[test]
    fn a_size_without_memory_changes_nothing() {
        let _guard = setup();
        make("one", OREAD).expect("it is made");
        for free in 0..4 {
            assert_eq!(with_free_pages(free, || control("one", "size 16384")), Err(ERR_NOMEM));
            assert_eq!(shared_pages(), 0);
        }
        let ctl = open("one/ctl", OWRITE).expect("it opens");
        for free in 0..2 {
            let written = with_allocations(free, || dev::write(&ctl, 0, b"size 16384"));
            assert_eq!((written, shared_pages()), (Err(ERR_NOMEM), 0));
        }
        crate::proc::tests::broken::keep_one();
        assert_eq!(with_free_pages(3, || control("one", "size 16384")), Ok(10));
        clear();
    }

    /// The memory outlives its name while it is attached, and no longer.
    #[test]
    fn memory_lasts_as_long_as_it_is_attached() {
        let _guard = setup();
        let dir = make("one", OREAD | ORCLOSE).expect("it is made");
        control("one", "size 8192").expect("it has a size");
        let first = attach(memory("one"), true).expect("it is attached");
        let second = attach(memory("one"), false).expect("and again");
        assert_eq!(second + 8192, first);
        assert_eq!((mapped(first), mapped(second).0), ((2, true), 4));
        assert!(!segment_at(second).expect("a segment").perms.write);
        drop(dir);
        assert_eq!((walk("one").err(), shared_pages()), (Some(ERR_NOENT), 2));
        detach(first + 5000).expect("it is detached");
        assert_eq!((detach(first), shared_pages()), (Err(ERR_BADADDR), 2));
        detach(second).expect("it is detached");
        assert_eq!((mapped(second).0, shared_pages()), (0, 0));
        for not_shared in [0x2_0000, USTKTOP - 1, 0] {
            assert_eq!(detach(not_shared), Err(ERR_BADADDR));
        }
    }

    #[test]
    fn an_attach_that_fails_changes_nothing() {
        let _guard = setup();
        make("big", OREAD).expect("it is made");
        control("big", "size 1048576").expect("it has a size");
        let segment = memory("big");
        assert_eq!(with_allocations(0, || attach(segment, true)), Err(ERR_NOMEM));
        assert_eq!(mapped(0).0, 0);
        for free in 0..4 {
            let segment = memory("big");
            assert_eq!(with_free_pages(free, || attach(segment, true)), Err(ERR_NOMEM));
            assert_eq!((segment_at(USTKTOP - USTACK_SIZE - 8192), mapped(0).0), (None, 0));
        }
        let bases: Vec<_> =
            (0..MAX_ATTACHED).map(|_| attach(memory("big"), true).expect("room")).collect();
        let (low, high) = (bases[MAX_ATTACHED - 1], bases[0]);
        assert_eq!(high - low, (MAX_ATTACHED - 1) << 20);
        let brk = |top| with_layout(|layout| layout.brk_move(top));
        assert!(brk(low).is_ok() && brk(low + 1).is_err() && brk(high).is_err());
        assert_eq!(attach(memory("big"), true), Err(ERR_ATTACHED));
        bases.into_iter().for_each(|base| detach(base).expect("it is detached"));
        assert_eq!(dev::memory(&open("big/ctl", OREAD).unwrap()).err(), Some(ERR_UNSUPPORTED));
        assert_eq!(dev::memory(&walk("big/data").unwrap()).err(), Some(ERR_BADUSE));
        clear();
        assert_eq!(shared_pages(), 0);
    }

    /// A child maps the pages themselves, at the same address, and each process lets go
    /// of them by itself.  A fork that has no room for the tables leaves nothing.
    #[test]
    fn a_child_shares_what_is_attached() {
        let _guard = setup();
        make("one", OREAD).expect("it is made");
        control("one", "size 8192").expect("it has a size");
        let base = attach(memory("one"), true).expect("it is attached");
        let read_only = attach(memory("one"), false).expect("it is attached");
        clear();
        let own = current_aspace();
        let before = usage();
        for free in 0..2 {
            assert_eq!(with_free_pages(free, || rfork(RFPROC, 1)), Err(ERR_NOMEM));
            assert_eq!((usage(), shared_pages()), (before, 2));
            assert_eq!(test_loaded_aspace(), own);
        }

        let fork = |free| with_allocations(free, || rfork(RFPROC, 1));
        let failures = (0..).take_while(|&free| {
            let forked = fork(free);
            let failed = forked.is_err();
            if let Ok(child) = forked {
                crate::proc::end_for_test(child);
                let _ = crate::proc::wait(child);
            }
            assert_eq!((usage(), shared_pages(), test_loaded_aspace()), (before, 2, own));
            failed
        });
        assert!(failures.count() > 0);

        let child = rfork(RFPROC, 1).expect("a child");
        assert_eq!(test_loaded_aspace(), own);
        detach(base).expect("it is detached");
        detach(read_only).expect("it is detached");
        assert_eq!((mapped(read_only).0, shared_pages()), (0, 2));
        let current = &crate::mach::mach().current;
        let parent = current.swap(child, Ordering::Relaxed);
        assert_eq!((mapped(base), mapped(read_only)), ((2, true), (4, false)));
        assert_eq!(segment_at(base).expect("a segment").kind, Kind::Shared);
        current.store(parent, Ordering::Relaxed);
        crate::proc::end_for_test(child);
        assert_eq!(shared_pages(), 0);
    }
}
