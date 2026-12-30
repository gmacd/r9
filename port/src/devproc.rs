//! The device of processes `#p`: Plan 9's `proc(3)`, a directory for each
//! process, named by its pid in decimal, with six files, and the file `crash`.
//!
//! `status` reads as one line of fixed-width fields with a space between: the
//! name, 27 bytes, and the state, 11, both filled up with spaces, and then, 11
//! wide and to the right, the pid, the parent's pid, 0 for none, and the user,
//! system and real times in milliseconds, and the same three of the children that it has
//! waited for and of theirs, but for the real time, which is the children's alone.  Those of a
//! process that runs while another reads them may be a time slice old.
//! A number too wide for its field makes the line longer.  Of
//! Plan 9's fields the user is left out, since there are no users, and so are
//! the memory size and the priorities, which the
//! kernel does not keep; the pids are r9's own.
//!
//! `args` reads as the arguments the process's last exec was given, as
//! [`Args`](crate::proc::Args) keeps them, with nothing after the last.  They
//! are joined with single spaces, so where one ends is ambiguous when an argument
//! is empty or holds a space, and they may hold any bytes.
//!
//! `ctl` takes the message `kill`, with space around it or not, which marks
//! the process to die as [`kill`](crate::proc::kill) says: one that is asleep
//! dies when something else wakes it.
//!
//! What is written to `note` is sent to the process, and to `notepg` to every process
//! in its note group but the one that writes, as [`note`](crate::proc::note) says: up to
//! a NUL and cut to 128 bytes, and otherwise as it is, a newline too.  A write of more
//! than 512 bytes is refused.  Both open to write only, by anybody.  `noteid` reads as
//! the number of the group, in decimal, which is 0 for a kernel process, and nothing
//! after it.  Of Plan 9's files, the read of `note` and the write of `noteid` are left
//! out.
//!
//! `crash` reads as the last programs that a fault ended, the oldest first, each as
//! [`Crash`](crate::proc::crash::Crash) says.  Writing `clear` to it, with space around it
//! or not, forgets them.  An open that truncates does not.  One read is of one moment, but in a
//! file read in pieces a crash that comes meanwhile can push the oldest out and shift the rest.
//!
//! The device keeps no state.  A qid holds the pid, and every call looks the
//! process up again, so a file outlives its process but then only fails.  A
//! process that has ended is not there, collected or not.  Pids count up in 64
//! bits and are never reused; if they came to wrap, a file left open would
//! show the later process with its pid, and a qid has room for 59 bits of it.
//!
//! What a read needs is copied out of the process table, and formatted after
//! its lock is released.  Each read is of one moment.  One read of 4 KiB of the
//! root is an exact snapshot, all processes in one hold of the lock.  A listing
//! read in pieces is by table slot, so when processes come or go between two
//! reads an entry may be missed or given twice, and a status read in pieces can
//! mix two moments.

use core::fmt::Write;

use alloc::sync::Arc;

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_NOENT, ERR_UNSUPPORTED, Name};
use crate::proc::crash;
use crate::proc::note::{self, Note};
use crate::proc::{self, Pid, State};
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The device of processes.
pub struct Processes;

/// The error string for a write to `ctl` that is no message it knows.
pub const ERR_BADCTL: &str = "bad process control message";

/// The width of the name in a status line.
const NAME_WIDTH: usize = 27;

/// The most bytes a status line holds, with both pids of twenty digits and times of up to three years.
const LINE_MAX: usize = NAME_WIDTH + 1 + 12 + 2 * 21 + 6 * 12;

/// The bits of a qid path below the pid, which hold the [`File`].
const FILE_BITS: u32 = 5;

/// The name of the file of the crashes, in the root.
const CRASH_NAME: &str = "crash";

/// What there is for each process, by the low bits of its qid path, and the file of the
/// crashes, which only the root has.
#[derive(Clone, Copy, PartialEq)]
enum File {
    Dir = 0,
    Status = 1,
    Ctl = 2,
    Args = 3,
    Note = 4,
    NoteGroup = 5,
    NoteId = 6,
    Crash = 12,
}

impl File {
    /// Whether the file opens to write, and not to read.
    fn is_written(self) -> bool {
        matches!(self, File::Ctl | File::Note | File::NoteGroup)
    }
}

/// The files of a process's directory and their names.
const FILES: [(File, &str); 6] = [
    (File::Status, "status"),
    (File::Ctl, "ctl"),
    (File::Args, "args"),
    (File::Note, "note"),
    (File::NoteGroup, "notepg"),
    (File::NoteId, "noteid"),
];

const _: () = assert!(FILES.len() + 1 < 1 << FILE_BITS, "a qid path has no room for another file");

/// The qid of `file` of the process `pid`.
fn qid_of(pid: Pid, file: File) -> Qid {
    let ty = if file == File::Dir { QTDIR } else { 0 };
    Qid { path: (pid as u64) << FILE_BITS | file as u64, version: 0, ty }
}

/// The process and the file `chan`, which is not the root, names.
fn file_of(chan: &Chan) -> (Pid, File) {
    file_at(chan.qid())
}

/// The process and the file `qid` is, where the root is the directory of process 0.
/// Panics for a file number [`qid_of`] never gives.
fn file_at(qid: Qid) -> (Pid, File) {
    let path = qid.path;
    let file = match path & ((1 << FILE_BITS) - 1) {
        0 => File::Dir,
        number if number == File::Crash as u64 => File::Crash,
        number => {
            let found = FILES.iter().find(|(file, _)| *file as u64 == number);
            found.expect("file_at: no file has the number").0
        }
    };
    ((path >> FILE_BITS) as Pid, file)
}

/// The qid of the device's root, the directory of the processes, which has the
/// path no process has.
pub fn root_qid() -> Qid {
    qid_of(0, File::Dir)
}

/// The qid of the file of the crashes.
fn crash_qid() -> Qid {
    qid_of(0, File::Crash)
}

/// Whether `chan` names the root.
fn is_root(chan: &Chan) -> bool {
    chan.qid() == root_qid()
}

/// Text in a fixed buffer, cut where that ends.
struct Text<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> Text<N> {
    /// The text `args` formats as.
    fn new(args: core::fmt::Arguments) -> Text<N> {
        let mut text = Text { bytes: [0; N], len: 0 };
        let _ = text.write_fmt(args);
        text
    }

    /// The text's bytes.
    fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl<const N: usize> Write for Text<N> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let room = &mut self.bytes[self.len..];
        let len = s.len().min(room.len());
        room[..len].copy_from_slice(&s.as_bytes()[..len]);
        self.len += len;
        Ok(())
    }
}

impl<const N: usize> AsRef<str> for Text<N> {
    fn as_ref(&self) -> &str {
        core::str::from_utf8(self.as_bytes()).unwrap_or("")
    }
}

/// What is left of a buffer for text of which the first `skip` bytes are not wanted.
struct Window<'a> {
    skip: u64,
    buf: &'a mut [u8],
    len: usize,
}

impl Write for Window<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.len += read_at(s.as_bytes(), self.skip, &mut self.buf[self.len..]);
        self.skip = self.skip.saturating_sub(s.len() as u64);
        if self.len == self.buf.len() { Err(core::fmt::Error) } else { Ok(()) }
    }
}

/// Read the crashes from `offset` on into `buf`, and return how much.
#[inline(never)]
fn read_crashes(offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let mut window = Window { skip: offset, buf, len: 0 };
    let _ = crash::all()?.iter().try_for_each(|crash| write!(window, "{crash}"));
    Ok(window.len)
}

/// The name of the directory of the process `pid`.
fn dir_name(pid: Pid) -> crate::Result<Name> {
    Name::new(Text::<{ dev::NAME_MAX }>::new(format_args!("{pid}")).as_bytes())
}

/// The pid of the directory `name` names: the decimal number and no other way
/// to write it.
fn pid_of(name: &[u8]) -> Option<Pid> {
    if name.starts_with(b"0") || !name.iter().all(u8::is_ascii_digit) {
        return None;
    }
    core::str::from_utf8(name).ok()?.parse().ok()
}

/// The word a status line has for `state`.
fn state_name(state: State) -> &'static str {
    match state {
        State::Free => "Free",
        State::Ready => "Ready",
        State::Running => "Running",
        State::Sleeping => "Sleeping",
        State::Dead => "Dead",
        State::Zombie => "Zombie",
    }
}

/// The status line of `info`, whose name is filled up by its bytes and not its
/// characters.
fn status_line(info: &proc::Info) -> Text<LINE_MAX> {
    let name = info.name(NAME_WIDTH);
    let fill = NAME_WIDTH - name.len();
    let state = state_name(info.state);
    let (pid, parent) = (info.pid, info.parent);
    let [user, system, real] = info.times.own.in_ms();
    let [their_user, their_system, their_real] = info.times.children.in_ms();
    Text::new(format_args!(
        "{name}{:fill$} {state:<11} {pid:>11} {parent:>11} \
         {user:>11} {system:>11} {real:>11} \
         {their_user:>11} {their_system:>11} {their_real:>11}\n",
        ""
    ))
}

/// Copy what `text` holds from `offset` on into `buf`, and return how much.
fn read_at(text: &[u8], offset: u64, buf: &mut [u8]) -> usize {
    let start = usize::try_from(offset).unwrap_or(text.len()).min(text.len());
    let n = buf.len().min(text.len() - start);
    buf[..n].copy_from_slice(&text[start..start + n]);
    n
}

impl Dev for Processes {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(dev::ERR_BADSPEC) }
    }

    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        if is_root(dir) {
            if elem == CRASH_NAME.as_bytes() {
                return Ok(crash_qid().into());
            }
            let pid = pid_of(elem).ok_or(ERR_NOENT)?;
            proc::info(pid)?;
            return Ok(qid_of(pid, File::Dir).into());
        }
        let (pid, _) = file_of(dir);
        proc::info(pid)?;
        let found = FILES.iter().find(|(_, name)| name.as_bytes() == elem);
        found.map(|(file, _)| qid_of(pid, *file).into()).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        if is_root(chan) {
            let name = core::str::from_utf8(crate::devroot::last_component(chan.name()));
            return dev::record_of(dev::PROC, chan.qid(), name.map_err(|_| ERR_NOENT)?).encode(buf);
        }
        let (pid, file) = file_of(chan);
        if file == File::Crash {
            return dev::record_of(dev::PROC, chan.qid(), CRASH_NAME).encode(buf);
        }
        proc::info(pid)?;
        let dir = dir_name(pid)?;
        let name = FILES.iter().find(|(other, _)| *other == file).map_or(dir.as_str(), |f| f.1);
        dev::record_of(dev::PROC, chan.qid(), name).encode(buf)
    }

    /// Each file goes one way, but for that of the crashes.
    fn perm(&self, qid: Qid) -> u32 {
        match file_at(qid).1 {
            File::Dir => 0o555,
            File::Crash => 0o666,
            file if file.is_written() => 0o222,
            _ => 0o444,
        }
    }

    /// Open each file the one way it goes, and that of the crashes both ways.  A create of
    /// one that is written comes here with [`OTRUNC`], and there is nothing to truncate.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if !is_root(&chan) {
            let (pid, file) = file_of(&chan);
            if file == File::Crash {
                let is_right = mode == OREAD || matches!(mode & !OTRUNC, OWRITE | ORDWR);
                return if is_right { Ok(chan) } else { Err(ERR_BADARG) };
            }
            proc::info(pid)?;
            if file.is_written() {
                return if mode & !OTRUNC == OWRITE { Ok(chan) } else { Err(ERR_BADARG) };
            }
        }
        if mode == OREAD { Ok(chan) } else { Err(ERR_BADARG) }
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if is_root(chan) {
            let pids = proc::pids().into_iter().filter(|&pid| pid != 0);
            let entries = core::iter::once(None).chain(pids.map(Some)).map(|pid| {
                let name = |args| Text::<20>::new(args);
                match pid {
                    None => (crash_qid(), name(format_args!("{CRASH_NAME}")), 0),
                    Some(pid) => (qid_of(pid, File::Dir), name(format_args!("{pid}")), 0),
                }
            });
            return dev::read_records_with_len(dev::PROC, offset, buf, entries);
        }
        let (pid, file) = file_of(chan);
        match file {
            File::Dir => {
                proc::info(pid)?;
                let files = FILES.map(|(file, name)| (qid_of(pid, file), name));
                dev::read_records(dev::PROC, offset, buf, &files)
            }
            File::Crash => read_crashes(offset, buf),
            File::Status => Ok(read_at(status_line(&proc::info(pid)?).as_bytes(), offset, buf)),
            File::Args => Ok(read_at(proc::args(pid)?.as_bytes(), offset, buf)),
            File::NoteId => {
                let group = Text::<20>::new(format_args!("{}", note::group(pid)?));
                Ok(read_at(group.as_bytes(), offset, buf))
            }
            File::Ctl | File::Note | File::NoteGroup => Err(ERR_UNSUPPORTED),
        }
    }

    /// Send the note in `buf`, or do what the message in it says to the process, which
    /// is looked up again in the hold that does it.
    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        let (pid, file) = file_of(chan);
        if file == File::Crash {
            if buf.trim_ascii() != b"clear" {
                return Err(ERR_BADCTL);
            }
            crash::clear();
            return Ok(buf.len());
        }
        proc::info(pid)?;
        match file {
            File::Note => note::post(pid, &Note::new(buf)?)?,
            File::NoteGroup => note::post_group(pid, &Note::new(buf)?)?,
            _ if buf.trim_ascii() == b"kill" => proc::kill(pid)?,
            _ => return Err(ERR_BADCTL),
        }
        Ok(buf.len())
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::format;
    use std::rc::Rc;
    use std::string::{String, ToString};
    use std::sync::MutexGuard;
    use std::vec::Vec;

    use super::*;
    use crate::arch::preempt_after;
    use crate::dev::ERR_PERM;
    use crate::proc::{
        ERR_GONE, NPROC, end_for_test, is_killed_for_test, kproc, lock_for_test, reset_for_test,
        run_for_test, up, with_table,
    };
    use crate::syscall::{OEXEC, ORCLOSE, ORDWR};

    /// A user process, running, that every process made after it is a child
    /// of, and its pid.
    fn setup() -> (MutexGuard<'static, ()>, Pid) {
        let guard = lock_for_test();
        reset_for_test();
        run_for_test("maker");
        (guard, up().expect("it runs"))
    }

    /// A user process that is a child of the running one, which runs on.
    fn child(name: &str) -> Pid {
        let aspace = crate::arch::aspace_make().expect("a space");
        crate::proc::uproc(name, aspace, crate::segment::Segments::new(), 0, 0, None)
    }

    fn set_state(pid: Pid, state: State) {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("it has a slot");
            table.procs[idx].state = state;
        });
    }

    /// The Chan `path` names below the root of the device.
    fn walk(path: &str) -> crate::Result<Arc<Chan>> {
        let mut chan = Chan::new(dev::PROC, root_qid(), b"/proc").expect("there is memory");
        for elem in path.split('/').filter(|elem| !elem.is_empty()) {
            let name = [chan.name(), b"/", elem.as_bytes()].concat();
            chan = dev::walk(&chan, elem.as_bytes(), &name)?;
        }
        Ok(chan)
    }

    fn open(path: &str, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::open(walk(path)?, mode)
    }

    /// What the file at `path` reads as.
    fn contents(path: &str) -> crate::Result<String> {
        let mut buf = [0u8; 256];
        let n = dev::read(&*open(path, OREAD)?, 0, &mut buf)?;
        Ok(String::from_utf8(buf[..n].to_vec()).expect("it is text"))
    }

    /// The names a read of the directory at `path` lists, each the name and the
    /// qid its own stat and its walk give.
    fn listing(path: &str) -> Vec<String> {
        let mut buf = [0u8; 8192];
        let n = dev::read(&open(path, OREAD).expect("it opens"), 0, &mut buf).expect("it reads");
        let (mut rest, mut names) = (&buf[..n], Vec::new());
        while !rest.is_empty() {
            let stat = ninep::Stat::decode(rest).expect("a record");
            let chan = walk(&format!("{path}/{}", stat.name)).expect("it is there");
            let mut own = [0u8; 256];
            let n = dev::stat(&chan, &mut own).expect("it has a stat");
            assert_eq!(ninep::Stat::decode(&own[..n]).expect("a record").name, stat.name);
            assert_eq!(chan.qid(), stat.qid);
            names.push(stat.name.into());
            rest = &rest[ninep::record_len(rest).expect("a size")..];
        }
        names
    }

    /// The status line has its fields where they belong, for each state a live
    /// process has, and for a name that is too long and not all ASCII.
    #[test]
    fn the_status_line_has_fixed_fields() {
        let (_guard, maker) = setup();
        assert_eq!(
            contents("1/status").as_deref(),
            Ok(
                "maker                       Ready                 1           0           0           0           0           0           0           0\n"
            )
        );
        let pid = child(&format!("{}\u{e9}long", "n".repeat(26)));
        for (state, word) in [
            (State::Ready, "Ready   "),
            (State::Running, "Running "),
            (State::Sleeping, "Sleeping"),
        ] {
            set_state(pid, state);
            let line = contents(&format!("{pid}/status")).expect("it reads");
            assert_eq!(line.len(), 136);
            assert_eq!(line[..28], format!("{}  ", "n".repeat(26)));
            assert_eq!(line[28..40], format!("{word}    "));
            assert_eq!(line[40..64], format!("{pid:>11} {maker:>11} "));
            assert_eq!(line[64..], format!("{}\n", ["          0"; 6].join(" ")));
        }
        let short = child("\u{e9}");
        let line = contents(&format!("{short}/status")).expect("it reads");
        assert_eq!((line.len(), &line[..3], &line[28..33]), (136, "\u{e9} ", "Ready"));
    }

    /// The longest line there is, with two pids of twenty digits, fits whole, and has the times
    /// in their order, in milliseconds.
    #[test]
    fn a_status_line_holds_the_widest_pids() {
        let (_guard, maker) = setup();
        let mut info = proc::info(maker).expect("it lives");
        info.pid = Pid::MAX;
        info.parent = Pid::MAX - 1;
        let spent = |first: u64| proc::Spent {
            user: first * 1_000_000,
            system: (first + 1) * 1_000_000,
            real: (first + 2) * 1_000_000,
        };
        info.times = proc::Times { own: spent(1), children: spent(4) };
        let text = status_line(&info);
        let line = core::str::from_utf8(text.as_bytes()).expect("it is text");
        assert_eq!(line.len(), LINE_MAX);
        let numbers = [1, 2, 3, 4, 5, 6].map(|time| format!("{time:>11}")).join(" ");
        let numbers = format!("{} {} {numbers}\n", Pid::MAX, Pid::MAX - 1);
        assert_eq!(line[40..], numbers);
    }

    /// A file reads in pieces and ends.
    #[test]
    fn a_status_reads_in_pieces() {
        let (_guard, _maker) = setup();
        let whole = contents("1/status").expect("it reads");
        let status = open("1/status", OREAD).expect("it opens");
        let mut got = Vec::new();
        let mut buf = [0u8; 7];
        loop {
            let n = status.read_next(&mut buf).expect("it reads");
            if n == 0 {
                break;
            }
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got, whole.as_bytes());
        assert_eq!(dev::read(&status, u64::MAX, &mut buf), Ok(0));
    }

    /// The root lists the live processes, kernel ones too, and none that has
    /// ended, whether its parent has collected it or not.  Each has the same
    /// files.
    #[test]
    fn the_root_lists_the_live_processes() {
        let (_guard, _maker) = setup();
        let pids = [child("a"), child("dead"), kproc("kernel", |_| {}, 0)];
        assert_eq!(listing(""), ["crash", "1", "2", "3", "4"]);
        end_for_test(pids[1]);
        assert!(with_table(|table| table.slot_of(pids[1]).is_some()));
        assert_eq!(listing(""), ["crash", "1", "2", "4"]);
        for pid in &listing("")[1..] {
            assert_eq!(listing(pid), FILES.map(|(_, name)| name));
        }
        for _ in 3..NPROC - 1 {
            child("filler");
        }
        assert_eq!(listing("").len(), NPROC);
    }

    /// The root reads in pieces, a whole record at a time and each once.
    #[test]
    fn the_root_reads_in_pieces() {
        let (_guard, _maker) = setup();
        for _ in 1..12 {
            child("p");
        }
        let root = open("", OREAD).expect("it opens");
        let mut buf = [0u8; 80];
        for want in ["crash".to_string()].into_iter().chain((1..=12).map(|pid| pid.to_string())) {
            let n = root.read_next(&mut buf).expect("it reads");
            let stat = ninep::Stat::decode(&buf[..n]).expect("one record");
            assert_eq!(stat.name, want);
        }
        assert_eq!(root.read_next(&mut buf), Ok(0));
        assert_eq!(root.read_at(0, &mut [0u8; 8]), Err(ninep::ERR_SHORT));
    }

    /// A walk finds a process by its pid written one way, and says of a number
    /// no process has that the process is not there.
    #[test]
    fn a_walk_takes_only_a_pid() {
        let (_guard, _maker) = setup();
        for name in ["0", "01", "+1", "-1", "1x", "x", " 1", "99999999999999999999999"] {
            assert_eq!(walk(name).err(), Some(ERR_NOENT));
        }
        assert_eq!(walk("2").err(), Some(ERR_GONE));
        assert_eq!(walk("1/nope").err(), Some(ERR_NOENT));
        assert_eq!(dev::attach(dev::PROC, b"1", b"#p1").err(), Some(dev::ERR_BADSPEC));
    }

    /// Whatever was walked to or opened while a process lived fails once it has
    /// ended, though its slot has another process in it by then, which nothing
    /// done to the old one's files touches.
    #[test]
    fn the_files_of_a_process_that_went_all_fail() {
        let (_guard, _maker) = setup();
        for collected in [false, true] {
            let pid = child("goes");
            let files = [("", OREAD), ("status", OREAD), ("args", OREAD), ("ctl", OWRITE)]
                .map(|(file, mode)| (format!("{pid}/{file}"), mode));
            let walked = files.each_ref().map(|(path, _)| walk(path).expect("it is there"));
            let opened = files.each_ref().map(|(path, mode)| open(path, *mode).expect("it opens"));
            end_for_test(pid);
            let next = collected.then(|| {
                assert_eq!(crate::proc::wait(pid).expect("it ended").0, pid);
                child("next")
            });
            for (chan, (path, mode)) in walked.into_iter().zip(&files) {
                assert_eq!(walk(path).err(), Some(ERR_GONE));
                assert_eq!(dev::stat(&chan, &mut [0u8; 256]).err(), Some(ERR_GONE));
                assert_eq!(dev::open(chan, *mode).err(), Some(ERR_GONE));
            }
            let mut buf = [0u8; 256];
            for chan in &opened[..3] {
                assert_eq!(dev::read(chan, 0, &mut buf), Err(ERR_GONE));
            }
            assert_eq!(dev::walk(&opened[0], b"status", b"status").err(), Some(ERR_GONE));
            for message in [&b"kill"[..], b"nonsense"] {
                assert_eq!(dev::write(&opened[3], 0, message), Err(ERR_GONE));
            }
            assert!(!next.is_some_and(is_killed_for_test));
        }
    }

    /// `ctl` marks a user process for `kill`, with the newline `echo` ends its
    /// line with or without, and does nothing for any other message, nor to a
    /// kernel process.
    #[test]
    fn ctl_takes_kill_and_nothing_else() {
        let (_guard, _maker) = setup();
        for message in [&b"kill"[..], b"kill\n", b" kill "] {
            let pid = child("victim");
            let ctl = open(&format!("{pid}/ctl"), OWRITE).expect("it opens");
            for wrong in [&b""[..], b"\n", b"kil", b"killed", b"kill 1", b"KILL", b"stop", b"\xff"]
            {
                assert_eq!(dev::write(&ctl, 0, wrong), Err(ERR_BADCTL));
            }
            assert!(!is_killed_for_test(pid));
            assert_eq!(dev::write(&ctl, 9, message), Ok(message.len()));
            assert!(is_killed_for_test(pid));
        }
        let kernel = kproc("kernel", |_| {}, 0);
        let ctl = open(&format!("{kernel}/ctl"), OWRITE).expect("it opens");
        assert_eq!(dev::write(&ctl, 0, b"kill"), Err(ERR_PERM));
        assert_eq!(dev::write(&ctl, 0, b"stop"), Err(ERR_BADCTL));
        assert!(!is_killed_for_test(kernel));
    }

    /// `ctl` and the files of notes open to write, as a create of one does too, and the
    /// rest to read.
    #[test]
    fn each_file_opens_one_way() {
        let (_guard, _maker) = setup();
        for path in ["", "1", "1/status", "1/args", "1/noteid", "1/ctl", "1/note", "1/notepg"] {
            for mode in [OREAD, OWRITE, OWRITE | OTRUNC, ORDWR, OEXEC, OREAD | OTRUNC, ORCLOSE] {
                let is_written = ["1/ctl", "1/note", "1/notepg"].contains(&path);
                let is_right = if is_written { mode & !OTRUNC == OWRITE } else { mode == OREAD };
                assert_eq!(open(path, mode).err(), (!is_right).then_some(ERR_BADARG));
            }
        }
        let ns = crate::namespace::boot().expect("there is memory");
        let made = |path: &[u8]| crate::namespace::create(&ns, path, OWRITE, 0).err();
        assert_eq!(made(b"/proc/1/ctl"), None);
        assert_eq!(made(b"/proc/1/new"), Some(ERR_UNSUPPORTED));
        assert_eq!(made(b"/proc/2/ctl"), Some(ERR_GONE));
    }

    /// Nothing under `/proc` can be removed, and the process lives on.
    #[test]
    fn a_remove_is_refused() {
        let (_guard, maker) = setup();
        let ns = crate::namespace::boot().expect("there is memory");
        for path in ["/proc/1", "/proc/1/status", "/proc/1/ctl", "/proc/1/args"] {
            assert_eq!(crate::namespace::remove(&ns, path.as_bytes()), Err(ERR_UNSUPPORTED));
        }
        assert!(!is_killed_for_test(maker));
        assert_eq!(listing("1"), FILES.map(|(_, name)| name));
    }

    /// A process that ends wherever a write of `kill` to it can be cut into is
    /// marked or gone, and the one that takes its slot is never marked.
    #[test]
    fn a_kill_never_hits_the_next_process_in_the_slot() {
        let (_guard, _maker) = setup();
        let (mut took, mut gone) = (false, false);
        for after in 0.. {
            let pid = child("goes");
            let ctl = open(&format!("{pid}/ctl"), OWRITE).expect("it opens");
            let next = Rc::new(Cell::new(0));
            let sink = Rc::clone(&next);
            let slot = |pid| with_table(|table| table.slot_of(pid));
            let other = move || {
                let old = slot(pid);
                end_for_test(pid);
                crate::proc::wait(pid).expect("it ended");
                sink.set(child("next"));
                assert!(old.is_some() && slot(sink.get()) == old);
            };
            let (wrote, cut) = preempt_after(after, other, || dev::write(&ctl, 0, b"kill"));
            took |= wrote == Ok(4);
            gone |= wrote == Err(ERR_GONE);
            assert!(wrote == Ok(4) || wrote == Err(ERR_GONE));
            assert!(!is_killed_for_test(next.get()));
            end_for_test(next.get());
            crate::proc::wait(next.get()).expect("it ended");
            if !cut {
                break;
            }
        }
        assert!(took && gone, "the end did not cut in everywhere");
    }
}
