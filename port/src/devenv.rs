//! The environment device `#e`: Plan 9's `env(3)`, a flat directory with a
//! file for each variable of an [`EnvGroup`].  A name is at most [`NAME_MAX`]
//! bytes of text, a value at most [`ENV_VALUE_MAX`] bytes of anything.  Every
//! step that needs memory and gets none fails and changes nothing.
//!
//! The group is that of the process that uses the device, so one name space
//! serves processes with groups of their own.  An open file stays in the group
//! it was opened in, whichever process reads, writes or closes it.
//!
//! A qid path is given out once, whatever the group, so a file whose variable
//! was removed is never taken for a later one.  The variables of a copy keep
//! their paths: the same path in two groups is one variable and its copy.
//!
//! The variables are behind one [`QLock`] per group, held only to read or
//! change them.  It is a sleeping lock because its holders allocate, and copy
//! up to a whole environment, which is too long with interrupts masked.  No
//! Chan is dropped under it and no other sleeping lock is taken under it,
//! but for a copy's own, which nobody else has seen yet.

use core::sync::atomic::{AtomicU64, Ordering};

use alloc::sync::Arc;
use alloc::vec::Vec;

use crate::chan::{Chan, Private, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_EXISTS, ERR_NOENT, ERR_NOMEM, ERR_UNSUPPORTED};
use crate::qlock::QLock;
use crate::syscall::{ENV_VALUE_MAX, OEXEC, ORCLOSE, ORDWR, OTRUNC};

/// The most variables a group holds.
pub const NENV: usize = 64;

/// The most bytes a variable's name holds.
pub const NAME_MAX: usize = 27;

/// The error string for making a variable in a group that holds [`NENV`].
pub const ERR_FULL: &str = "environment full";

/// The error string for a name longer than [`NAME_MAX`].
pub const ERR_LONGNAME: &str = "name too long";

/// The error string for a write past [`ENV_VALUE_MAX`].
pub const ERR_LONGVALUE: &str = "value too long";

/// The qid path of the device's root; the variables' are above it.
const ROOT_PATH: u64 = 0;

/// The qid path the next variable made takes.
static NEXT_PATH: AtomicU64 = AtomicU64::new(ROOT_PATH + 1);

/// A qid path no variable has had.
fn new_path() -> u64 {
    NEXT_PATH.fetch_add(1, Ordering::Relaxed)
}

/// The environment device.
pub struct Env;

/// The variables of a group of processes, shared as an `Arc<EnvGroup>` the
/// way the descriptor group is: a fork shares the group, copies it with
/// `RFENVG`, or starts an empty one with `RFCENVG`.
pub struct EnvGroup {
    vars: QLock<Vec<Var>>,
}

/// One variable: the path and version of its qid, its name, and its value.
struct Var {
    path: u64,
    version: u32,
    name: [u8; NAME_MAX],
    name_len: u8,
    value: Vec<u8>,
}

impl Var {
    /// The variable's qid as it is now: the version counts its changes.
    fn qid(&self) -> Qid {
        Qid { path: self.path, version: self.version, ty: 0 }
    }

    /// The variable's name, which was text when the variable was made.
    fn name(&self) -> &str {
        core::str::from_utf8(&self.name[..self.name_len as usize]).unwrap_or("")
    }

    /// A copy with a value of its own, or an error when there is no memory.
    fn copy(&self) -> crate::Result<Var> {
        let mut value = Vec::new();
        value.try_reserve_exact(self.value.len()).map_err(|_| ERR_NOMEM)?;
        value.extend_from_slice(&self.value);
        Ok(Var { value, ..*self })
    }

    /// Put `buf` in the value at `offset`, with zeros in any gap before it.
    fn write(&mut self, offset: u64, buf: &[u8]) -> crate::Result<usize> {
        let start = usize::try_from(offset).ok().filter(|&start| start <= ENV_VALUE_MAX);
        let start = start.ok_or(ERR_LONGVALUE)?;
        let end = start + buf.len();
        if end > ENV_VALUE_MAX {
            return Err(ERR_LONGVALUE);
        }
        if end > self.value.len() {
            self.value.try_reserve_exact(end - self.value.len()).map_err(|_| ERR_NOMEM)?;
            self.value.resize(end, 0);
        }
        self.value[start..end].copy_from_slice(buf);
        self.version = self.version.wrapping_add(1);
        Ok(buf.len())
    }

    /// Empty the value and free its memory.
    fn truncate(&mut self) {
        self.value = Vec::new();
        self.version = self.version.wrapping_add(1);
    }
}

impl EnvGroup {
    /// A group with no variables, or an error when there is no memory.
    pub fn new() -> crate::Result<Arc<EnvGroup>> {
        Arc::try_new(EnvGroup { vars: QLock::new(Vec::new()) }).map_err(|_| ERR_NOMEM)
    }

    /// A group of its own with the same variables, as they are in one hold of
    /// the lock, or an error when there is no memory.
    pub fn copy(&self) -> crate::Result<Arc<EnvGroup>> {
        let copy = EnvGroup::new()?;
        self.vars.with(|from| {
            copy.vars.with(|to| {
                to.try_reserve_exact(from.len()).map_err(|_| ERR_NOMEM)?;
                for var in from.iter() {
                    to.push(var.copy()?);
                }
                Ok(())
            })
        })?;
        Ok(copy)
    }

    /// Whether a process is in the middle of a step on the group.
    #[cfg(test)]
    pub(crate) fn is_busy(&self) -> bool {
        self.vars.is_held()
    }

    /// The group `chan` is in: the one it was opened in, or the running
    /// process's when it is not open.
    fn of(chan: &Chan) -> Arc<EnvGroup> {
        match chan.private() {
            Private::Env(group) => group,
            _ => crate::proc::current_env(),
        }
    }

    /// Run `f` with the variable `chan` names, or fail when it is gone.
    fn with_var<R>(
        &self,
        chan: &Chan,
        f: impl FnOnce(&mut Var) -> crate::Result<R>,
    ) -> crate::Result<R> {
        self.vars.with(|vars| {
            let path = chan.qid().path;
            f(vars.iter_mut().find(|var| var.path == path).ok_or(ERR_NOENT)?)
        })
    }

    /// Make the empty variable `name` with the qid path `path`.
    fn make(&self, path: u64, name: &[u8]) -> crate::Result<()> {
        if name.is_empty() || core::str::from_utf8(name).is_err() {
            return Err(dev::ERR_BADPATH);
        }
        let mut bytes = [0u8; NAME_MAX];
        bytes.get_mut(..name.len()).ok_or(ERR_LONGNAME)?.copy_from_slice(name);
        self.vars.with(|vars| {
            if vars.iter().any(|var| var.name().as_bytes() == name) {
                return Err(ERR_EXISTS);
            }
            if vars.len() == NENV {
                return Err(ERR_FULL);
            }
            vars.try_reserve(1).map_err(|_| ERR_NOMEM)?;
            let var = Var {
                path,
                version: 0,
                name: bytes,
                name_len: name.len() as u8,
                value: Vec::new(),
            };
            vars.push(var);
            Ok(())
        })
    }
}

/// The qid of the device's root, the directory of the variables.
pub fn root_qid() -> Qid {
    Qid { path: ROOT_PATH, version: 0, ty: QTDIR }
}

/// Whether a variable opens with `mode`: to read, to write or both, truncated
/// or removed on close if asked, but not to execute.
fn check_mode(mode: u64) -> crate::Result<()> {
    let access = mode & !(OTRUNC | ORCLOSE);
    if access <= ORDWR && access != OEXEC { Ok(()) } else { Err(ERR_BADARG) }
}

impl Dev for Env {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Qid> {
        if spec.is_empty() { Ok(root_qid()) } else { Err(dev::ERR_BADSPEC) }
    }

    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Qid> {
        EnvGroup::of(dir).vars.with(|vars| {
            let found = vars.iter().find(|var| var.name().as_bytes() == elem);
            found.map(Var::qid).ok_or(ERR_NOENT)
        })
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            let name = core::str::from_utf8(crate::devroot::last_component(chan.name()));
            return dev::record_of(dev::ENV, root_qid(), name.map_err(|_| ERR_NOENT)?).encode(buf);
        }
        EnvGroup::of(chan).with_var(chan, |var| {
            dev::record_with_len(dev::ENV, var.qid(), var.name(), var.value.len() as u64)
                .encode(buf)
        })
    }

    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        let group = EnvGroup::of(&chan);
        if chan.qid().is_dir() {
            dev::open_directory(mode)?;
        } else {
            check_mode(mode)?;
            group.with_var(&chan, |var| {
                if mode & OTRUNC != 0 {
                    var.truncate();
                }
                Ok(())
            })?;
        }
        chan.set_private(Private::Env(group));
        Ok(chan)
    }

    /// Make a variable.  The permissions say nothing here, except that a
    /// directory is refused.  The Chan comes first, since the variable, once
    /// made, is there for others to use and is not taken back.
    fn create(&self, dir: &Chan, name: &[u8], mode: u64, perm: u32) -> crate::Result<Arc<Chan>> {
        check_mode(mode)?;
        if perm & ninep::DMDIR != 0 {
            return Err(ERR_BADARG);
        }
        let group = EnvGroup::of(dir);
        let qid = Qid { path: new_path(), version: 0, ty: 0 };
        let chan = dir.child(qid, name)?;
        group.make(qid.path, name)?;
        chan.set_private(Private::Env(group));
        Ok(chan)
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if chan.mode().is_some_and(|mode| mode & ORCLOSE != 0) {
            let _ = self.remove(chan);
        }
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        let group = EnvGroup::of(chan);
        if chan.qid().is_dir() {
            return group.vars.with(|vars| {
                let children =
                    vars.iter().map(|var| (var.qid(), var.name(), var.value.len() as u64));
                dev::read_records_with_len(dev::ENV, offset, buf, children)
            });
        }
        group.with_var(chan, |var| {
            let start = usize::try_from(offset).unwrap_or(usize::MAX).min(var.value.len());
            let n = buf.len().min(var.value.len() - start);
            buf[..n].copy_from_slice(&var.value[start..start + n]);
            Ok(n)
        })
    }

    fn write(&self, chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
        EnvGroup::of(chan).with_var(chan, |var| var.write(offset, buf))
    }

    fn remove(&self, chan: &Chan) -> crate::Result<()> {
        if chan.qid().is_dir() {
            return Err(ERR_UNSUPPORTED);
        }
        EnvGroup::of(chan).vars.with(|vars| {
            let path = chan.qid().path;
            let at = vars.iter().position(|var| var.path == path).ok_or(ERR_NOENT)?;
            vars.remove(at);
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;
    use std::boxed::Box;
    use std::format;
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
    use std::rc::Rc;
    use std::string::String;
    use std::sync::MutexGuard;

    use super::*;
    use crate::arch::preempt_after;
    use crate::proc::{Pid, State, lock_for_test, reset_for_test, up, uproc, with_table};
    use crate::syscall::{OREAD, OWRITE};
    use crate::testalloc::with_allocations;

    /// A fresh process table with one user process, running.
    fn setup() -> MutexGuard<'static, ()> {
        let guard = lock_for_test();
        reset_for_test();
        run(process());
        guard
    }

    /// A user process, with an empty environment of its own.
    fn process() -> Pid {
        let aspace = crate::arch::aspace_make().expect("a space");
        uproc("p", aspace, crate::segment::Segments::new(), 0, 0, None)
    }

    /// Make `pid` this CPU's running process, as the scheduler does.
    fn run(pid: Pid) {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("the process has a slot");
            table.procs[idx].state = State::Running;
        });
        crate::mach::mach().current.store(pid, Ordering::Relaxed);
    }

    fn root() -> Arc<Chan> {
        Chan::new(dev::ENV, root_qid(), b"/env").expect("there is memory")
    }

    fn make(name: &str, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::create(&root(), name.as_bytes(), mode, 0)
    }

    /// The Chan of the variable `name` in the running process's group, not
    /// open.
    fn walk(name: &str) -> crate::Result<Arc<Chan>> {
        let root = root();
        Ok(root
            .child(dev::walk(dev::ENV, &root, name.as_bytes())?, name.as_bytes())
            .expect("there is memory"))
    }

    fn open(name: &str, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::open(walk(name)?, mode)
    }

    /// The bytes a read of `chan` at `offset` gives.
    fn read(chan: &Chan, offset: u64) -> crate::Result<Vec<u8>> {
        let mut buf = [0xffu8; 32];
        dev::read(chan, offset, &mut buf).map(|n| buf[..n].to_vec())
    }

    /// The value of the variable `name` in the running process's group.
    fn value(name: &str) -> crate::Result<Vec<u8>> {
        read(&*open(name, OREAD)?, 0)
    }

    /// The names a read of the directory lists, with their lengths.
    fn listing() -> Vec<(String, u64)> {
        let dir = dev::open(root(), OREAD).expect("the directory opens");
        let mut buf = [0u8; 8192];
        let n = dev::read(&dir, 0, &mut buf).expect("the directory reads");
        let (mut rest, mut names) = (&buf[..n], Vec::new());
        while !rest.is_empty() {
            let stat = ninep::Stat::decode(rest).expect("a record");
            names.push((stat.name.into(), stat.length));
            rest = &rest[u16::from_le_bytes([rest[0], rest[1]]) as usize..];
        }
        names
    }

    /// The qid and length the stat of `chan` gives.
    fn stat(chan: &Chan) -> (Qid, u64) {
        let mut buf = [0u8; dev::RECORD_MAX];
        let n = dev::stat(chan, &mut buf).expect("it stats");
        let stat = ninep::Stat::decode(&buf[..n]).expect("a record");
        (stat.qid, stat.length)
    }

    /// A write goes in at its offset, over what is there and past the end with
    /// zeros in the gap, and a read past the end gives nothing.  The stat has
    /// the length and a version that each change moves.  A write that would
    /// pass the limit changes nothing.
    #[test]
    fn a_value_is_read_and_written_at_offsets() {
        let _guard = setup();
        let var = make("v", ORDWR).expect("it is made");
        assert_eq!((read(&var, 0), stat(&var)), (Ok(Vec::new()), (var.qid(), 0)));
        assert_eq!(dev::write(&var, 0, b"abcd"), Ok(4));
        assert_eq!(dev::write(&var, 2, b"X"), Ok(1));
        assert_eq!(dev::write(&var, 6, b"z"), Ok(1));
        assert_eq!(read(&var, 0).expect("it reads"), b"abXd\0\0z");
        assert_eq!(read(&var, 5).expect("it reads"), b"\0z");
        for past in [7, 8, u64::MAX] {
            assert_eq!(read(&var, past), Ok(Vec::new()));
        }
        assert_eq!(stat(&var), (Qid { version: 3, ..var.qid() }, 7));

        let most = ENV_VALUE_MAX as u64;
        for (offset, len) in [(0, ENV_VALUE_MAX + 1), (most, 1), (most + 1, 0), (u64::MAX, 1)] {
            assert_eq!(dev::write(&var, offset, &std::vec![b'q'; len]), Err(ERR_LONGVALUE));
        }
        assert_eq!(read(&var, 0).expect("it reads"), b"abXd\0\0z");
        assert_eq!(dev::write(&var, most - 1, b"!"), Ok(1));
        assert_eq!((stat(&var).1, read(&var, most - 1)), (most, Ok(b"!".to_vec())));
    }

    /// An open with `OTRUNC` empties the value and one without keeps it, and a
    /// mode the device does not serve fails and empties nothing.
    #[test]
    fn a_truncating_open_empties_the_value() {
        let _guard = setup();
        dev::write(&*make("v", OWRITE).expect("it is made"), 0, b"old").expect("it writes");
        for mode in [OEXEC | OTRUNC, 128 | OTRUNC] {
            assert_eq!(open("v", mode).err(), Some(ERR_BADARG));
        }
        open("v", OWRITE).expect("it opens");
        assert_eq!(value("v").expect("it reads"), b"old");
        open("v", OWRITE | OTRUNC).expect("it opens");
        assert_eq!(value("v"), Ok(Vec::new()));
    }

    /// A create that is refused makes nothing: a name too long, not text or
    /// taken, a mode or permission the device does not serve, and a full
    /// group, which has room again after a remove.
    #[test]
    fn a_refused_create_makes_nothing() {
        let _guard = setup();
        let longest = "n".repeat(NAME_MAX);
        make(&longest, OWRITE).expect("the longest name is made");
        let refused = |name: &[u8], mode, perm, err| {
            let before = listing();
            assert_eq!(dev::create(&root(), name, mode, perm).err(), Some(err));
            assert_eq!(listing(), before);
        };
        refused("n".repeat(NAME_MAX + 1).as_bytes(), OWRITE, 0, ERR_LONGNAME);
        refused(b"\xff", OWRITE, 0, dev::ERR_BADPATH);
        refused(b"", OWRITE, 0, dev::ERR_BADPATH);
        refused(longest.as_bytes(), OWRITE, 0, ERR_EXISTS);
        refused(b"x", OEXEC, 0, ERR_BADARG);
        refused(b"x", OREAD, ninep::DMDIR, ERR_BADARG);
        for n in 1..NENV {
            make(&format!("v{n}"), OWRITE).expect("it is made");
        }
        refused(b"x", OWRITE, 0, ERR_FULL);
        dev::remove(&*walk("v7").expect("it is there")).expect("it goes");
        make("x", OWRITE).expect("there is room again");
        assert_eq!(listing().len(), NENV);
    }

    /// A removed variable is gone from the directory and for those who have it
    /// open, and a later one of the same name is another file.  The directory
    /// is not removed.
    #[test]
    fn a_removed_variable_does_not_come_back() {
        let _guard = setup();
        let old = make("v", ORDWR).expect("it is made");
        make("w", OWRITE).expect("it is made");
        dev::remove(&old).expect("it goes");
        assert_eq!(listing(), [("w".into(), 0)]);
        let new = make("v", ORDWR).expect("it is made again");
        assert_ne!(new.qid().path, old.qid().path);
        assert_eq!(read(&old, 0), Err(ERR_NOENT));
        assert_eq!(dev::write(&old, 0, b"x"), Err(ERR_NOENT));
        assert_eq!(dev::remove(&old), Err(ERR_NOENT));
        assert_eq!(listing(), [("w".into(), 0), ("v".into(), 0)]);
        dev::remove(&new).expect("it goes");
        assert_ne!(make("v", ORDWR).expect("it is made again").qid().path, new.qid().path);
        assert_eq!(dev::remove(&root()), Err(ERR_UNSUPPORTED));
    }

    /// `ORCLOSE` removes the variable when the last reference to the Chan
    /// drops and not before, from the group it was opened in though a process
    /// of another group drops it.
    #[test]
    fn remove_on_close_waits_for_the_last_reference() {
        let _guard = setup();
        let owner = up().expect("a process");
        let other = process();
        make("made", OWRITE).expect("it is made");
        for open_it in [
            || make("v", OWRITE | ORCLOSE).expect("it is made"),
            || {
                make("v", OWRITE).expect("it is made");
                open("v", OREAD | ORCLOSE).expect("it opens")
            },
        ] {
            let first = open_it();
            let second = Arc::clone(&first);
            drop(first);
            assert!(walk("v").is_ok());
            run(other);
            make("v", OWRITE).expect("the other has one too");
            drop(second);
            assert!(walk("v").is_ok());
            dev::remove(&*walk("v").expect("it is there")).expect("it goes");
            run(owner);
            assert_eq!(walk("v").err(), Some(ERR_NOENT));
        }
        assert_eq!(listing(), [("made".into(), 0)]);
    }

    /// A copy has the values and the qid paths and is changed apart, and a
    /// variable made in one after the copy shares no path with the other's.
    #[test]
    fn a_copy_is_independent() {
        let _guard = setup();
        let var = make("v", ORDWR).expect("it is made");
        dev::write(&var, 0, b"old").expect("it writes");
        let copy = crate::proc::current_env().copy().expect("there is memory");
        let copied = walk("v").expect("it is there");
        copied.set_private(Private::Env(Arc::clone(&copy)));
        copied.set_open(ORDWR);

        assert_eq!(read(&copied, 0).expect("the copy reads"), b"old");
        dev::write(&copied, 0, b"NEW").expect("it writes");
        assert_eq!(value("v").expect("it reads"), b"old");
        dev::remove(&var).expect("it goes");
        assert_eq!(read(&copied, 0).expect("the copy reads"), b"NEW");
        let (a, b) = {
            let mine = make("b", OWRITE).expect("it is made");
            let theirs = root();
            theirs.set_private(Private::Env(copy));
            (dev::create(&theirs, b"a", OWRITE, 0), mine)
        };
        assert_ne!(a.expect("it is made").qid().path, b.qid().path);
    }

    /// A Chan that is not open is in the group of the process that uses it, and
    /// an open one, of a variable or of the directory, in the group it was
    /// opened in.
    #[test]
    fn an_open_file_stays_in_its_group() {
        let _guard = setup();
        let var = make("v", ORDWR).expect("it is made");
        dev::write(&var, 0, b"mine").expect("it writes");
        let dir = dev::open(root(), OREAD).expect("the directory opens");
        let walked = walk("v").expect("it is there");

        run(process());
        assert_eq!(read(&var, 0).expect("it reads"), b"mine");
        assert_ne!(read(&dir, 0).map(|records| records.len()), Ok(0));
        assert!(listing().is_empty());
        assert_eq!(dev::open(walked, OREAD).err(), Some(ERR_NOENT));
        assert_eq!(walk("v").err(), Some(ERR_NOENT));
    }

    /// A union directory whose second member is `#e` lists the group of the
    /// process that opened it, though a process of another group is the first
    /// to read it.
    #[test]
    fn an_open_union_stays_in_its_group() {
        use crate::syscall::{MAFTER, MREPL};

        let _guard = setup();
        make("mine", OWRITE).expect("it is made");
        let ns = crate::proc::current_ns();
        let walk = |path, cross| crate::namespace::lookup(&ns, path, cross).expect("it walks");
        let bin = walk(b"/bin", false);
        ns.bind(&walk(b"/tmp", true), &bin, MREPL).expect("the bind takes");
        ns.bind(&walk(b"/env", true), &bin, MAFTER).expect("the bind takes");
        let union = dev::open(walk(b"/bin", true), OREAD).expect("the union opens");

        run(process());
        make("other", OWRITE).expect("it is made");
        let mut buf = [0u8; 256];
        let n = union.read_next(&mut buf).expect("the union reads");
        assert_eq!(ninep::Stat::decode(&buf[..n]).expect("one record").name, "mine");
        assert_eq!(union.read_next(&mut buf), Ok(0));
    }

    /// Whatever allocation of a step fails, the step fails with it and leaves
    /// the group as it was: a create, which allocates the Chan and then room
    /// in the table, a write, and a copy.
    #[test]
    fn running_out_of_memory_changes_nothing() {
        let _guard = setup();
        let group = crate::proc::current_env();
        let dir = root();
        for allocations in 0..2 {
            let made = with_allocations(allocations, || dev::create(&dir, b"a", OWRITE, 0));
            assert_eq!((made.err(), listing()), (Some(ERR_NOMEM), Vec::new()));
        }
        for name in ["a", "b"] {
            let var = make(name, OWRITE).expect("it is made");
            assert_eq!(with_allocations(0, || dev::write(&var, 0, b"abc")), Err(ERR_NOMEM));
            assert_eq!(stat(&var).1, 0);
            dev::write(&var, 0, b"abc").expect("it writes");
        }
        for allocations in 0..4 {
            let copy = with_allocations(allocations, || group.copy());
            assert_eq!(copy.err(), Some(ERR_NOMEM));
        }
        assert!(with_allocations(4, || group.copy()).is_ok());
        assert_eq!(listing(), [("a".into(), 3), ("b".into(), 3)]);
    }

    /// Two processes of one group that make the same name at once make one
    /// variable, wherever the second cuts in: one is told that it exists.  A
    /// second that cuts into the first's hold waits, and has its turn after.
    #[test]
    fn two_creates_of_a_name_make_one_variable() {
        struct SwitchedOut;

        let _guard = lock_for_test();
        let mut waited = false;
        for after in 0.. {
            reset_for_test();
            let (a, b) = (process(), process());
            run(a);
            let group = crate::proc::current_env();
            let second = Rc::new(Cell::new(None));
            let (sink, shared) = (Rc::clone(&second), Arc::clone(&group));
            let other = move || {
                run(b);
                let switched_out = || resume_unwind(Box::new(SwitchedOut));
                let unwound = catch_unwind(AssertUnwindSafe(|| {
                    preempt_after(usize::MAX, switched_out, || {
                        sink.set(Some(shared.make(new_path(), b"v")))
                    })
                }));
                let payload = unwound.err().expect("the second is unwound");
                assert!(payload.is::<SwitchedOut>(), "the second panicked");
                crate::arch::splx(crate::arch::IntrStatus::Enabled);
                run(a);
            };
            let (first, cut) = preempt_after(after, other, || group.make(new_path(), b"v"));
            let second = second.take().unwrap_or_else(|| {
                waited = true;
                run(b);
                group.make(new_path(), b"v")
            });
            let refused = first.err().or(second.err());
            assert!(first.is_ok() != second.is_ok(), "one of the two makes it");
            assert_eq!(refused, Some(ERR_EXISTS));
            run(a);
            assert_eq!(listing().len(), 1);
            if !cut {
                break;
            }
        }
        assert!(waited, "the second did not cut into the hold");
        reset_for_test();
    }
}
