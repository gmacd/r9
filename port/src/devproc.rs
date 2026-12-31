//! The device of processes `#p`: Plan 9's `proc(3)`, a directory for each
//! process, named by its pid in decimal, with the files below, and the files `crash`
//! and `broken`.
//!
//! `status` reads as one line of fixed-width fields with a space between: the
//! name, 27 bytes, the user, 27, and the state, 11, all filled up with spaces, and then, 11
//! wide and to the right, the pid, the parent's pid, 0 for none, and the user,
//! system and real times in milliseconds, and the same three of the children that it has
//! waited for and of theirs, but for the real time, which is the children's alone.  Those of a
//! process that runs while another reads them may be a time slice old.
//! A number too wide for its field makes the line longer.  Of
//! Plan 9's fields the memory size and the priorities are left out, which the kernel does not
//! keep; the pids are r9's own.
//!
//! `args` reads as the arguments the process's last exec was given, as
//! [`Args`](crate::proc::Args) keeps them, with nothing after the last.  They
//! are joined with single spaces, so where one ends is ambiguous when an argument
//! is empty or holds a space, and they may hold any bytes.
//!
//! `ctl` takes a message, with space around it or not, and opens to read too.  `kill` marks the
//! process to die as [`kill`](crate::proc::kill) says: one that is asleep dies when something else
//! wakes it.  The others are for debuggers, and [`proc::stop`] says what a stop is.  `stop` asks
//! for one and waits until the process is still, `waitstop` only waits, `start` has a stopped
//! process go on or takes back a stop that has not come yet, and `startstop` starts one and waits.
//! `stopall`, `startall` and `startstopall` are `stop`, `start` and `startstop` for all processes
//! that have the memory of this one: `startstopall` has them go on until one stops, stops the others
//! and returns when all are still.  One that is asleep in a call counts as still, also when nothing
//! can interrupt its sleep, and stops when the call is done.  Whoever writes one of these must be
//! allowed to control every one of them.
//! `step` does what `startstop` does for one instruction, and a system call is one.
//! `startsyscall` does it up to the entry of the next system call, and from there to the end of
//! that one.  A child that is forked meanwhile stops at its own first call.
//! `hang` has the process, and children that it forks from then on, stop after each exec, and
//! `nohang` ends that.  A read gives the pid and, when it is stopped, why: `stop`, `hang`,
//! `breakpoint`, `step`, `syscall` at the entry of one and `syscall done` at the end, or `note`
//! and the note, or `pending` when it is to stop, or `broken` and the reason when a fault ended it
//! and it is kept; and a newline.  To such a one `kill` is all that still does something.  It has
//! given back all it had when the write returns, unless a CPU still has it or another process is
//! ending it.
//!
//! What is written to `note` is sent to the process, and to `notepg` to every process
//! in its note group but the one that writes, as [`note`](crate::proc::note) says: up to
//! a NUL and cut to 128 bytes, and otherwise as it is, a newline too.  A write of more
//! than 512 bytes is refused.  Both open to write only.  A note to a group passes over the processes
//! that the one who writes may send none.  `noteid` reads as
//! the number of the group, in decimal, which is 0 for a kernel process, and nothing
//! after it.  Of Plan 9's files, the read of `note` and the write of `noteid` are left
//! out.
//!
//! The rest is for debuggers.  `regs`, `fpregs` and `mem` can be read while the process is still,
//! as [`inspect`](crate::proc::read_memory) says, and written while it is stopped.  `regs` is x0 to
//! x30, the stack pointer, the program counter and the processor's state, each in 8 bytes, the
//! lowest first.  `fpregs` is the 32 vector registers of 16 bytes, and then the status and the
//! control register in 8 bytes each.  A write to either is of the whole, and of the processor's
//! state it changes only the flags N, Z, C and V.  `mem` is the memory, by address: a read or a
//! write ends at the end of a segment at the latest.  A write to the text is seen by that process
//! and those who share its memory, and not by a child that has a copy.  It fails with `process is
//! running` while a CPU has any of them.  So a breakpoint is a `brk` that is written there: the
//! process stops at it when somebody waits for a stop, and else it is a fault.  The other files
//! are only read.  `syscall` has the call that a traced process is in or was stopped at, as
//! [`CallText`] says, and is empty for any other.  `segment` has a line for each segment: its type,
//! `R` when it is only read, where it starts and ends, in hex, and how many hold its memory.
//! `members` has the pids of all processes with this memory, its own too, in decimal, each in a
//! line, the lowest first.  It is of the memory that the process had at the open, so it still tells
//! of the others when that one has ended or has other memory, and is empty when none is left.
//! Whoever reads it must be allowed to control all of them.  `fd`
//! has the name of the current directory, and then a line for each descriptor: its number, `r`,
//! `w` or `rw`, the letter of the device, which of its trees the file is in, the file's qid, the
//! most that one call moves, the offset, the number of the connection by which it is mounted, 0 if it
//! isn't, and the name.  `text` is the file that the process runs,
//! which its last exec opened; it reads whatever became of the name since.  `ns` has the commands
//! that make the name space again, as [`Nspace::binds`](crate::namespace::Nspace::binds) says, with
//! the names as `rc` takes them, and then `cd` and the current directory.  One that is kept after
//! a fault has its `regs`, `mem` and `segment`, but no file any more; `crash` has the name of its
//! program.
//!
//! Only the process's user and the host's owner may use the files but `status`, `args` and `ns`, as
//! each read and write asks, and in `crash` others see only what ended of their own.  A process
//! that has [changed its user](crate::proc::become_user) is the host's owner's until its next exec.
//!
//! `crash` reads as the last programs that a fault ended, the oldest first, each as
//! [`Crash`](crate::proc::crash::Crash) says.  Writing `clear` to it, with space around it
//! or not, forgets them.  An open that truncates does not.  One read is of one moment, but in a
//! file read in pieces a crash that comes meanwhile can push the oldest out and shift the rest.
//!
//! `broken` reads as how many processes are kept at most after a fault, in decimal, and a newline,
//! and takes another number, up to 8.  The oldest end when there are more.
//!
//! A qid holds the pid, and every call looks the
//! process up again, so a file outlives its process but then only fails.  An open `mem` or `members` is of the
//! memory that the process had at the open, and `mem` fails once an exec has given it another.  The
//! device keeps no other state.  A
//! process that has ended is not there, collected or not.  Pids count up in 64
//! bits and are never reused; if they came to wrap, a file left open would
//! show the later process with its pid, and a qid has room for 59 bits of it.
//!
//! What a read needs is copied out of the process table, and formatted after
//! its lock is released.  Each read is of one moment.  One read of 4 KiB of the
//! root has all processes of one hold of the lock, and then looks for the user of each.  A listing
//! read in pieces is by table slot, so when processes come or go between two
//! reads an entry may be missed or given twice, and a status read in pieces can
//! mix two moments.

use alloc::sync::Arc;
use alloc::vec::Vec;
use core::fmt::Write as _;

use crate::arch::{FpState, UserRegisters};
use crate::chan::{Chan, Node, Place, Private, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_NOENT, ERR_UNSUPPORTED, Lines, Name, Owner, Text};
use crate::devmnt;
use crate::devsrv;
use crate::namespace::Order;
use crate::proc::crash;
use crate::proc::note::{self, Note};
use crate::proc::{self, Pid, Reason, SpaceId, State};
use crate::segment::{Kind, Segment};
use crate::syscall::{CallText, IOUNIT, ORDWR, OREAD, OTRUNC, OWRITE};

/// The device of processes.
pub struct Processes;

/// The error string for a write to `ctl` that is no message it knows.
pub const ERR_BADCTL: &str = "bad process control message";

/// The width of the name in a status line, and of the user.
const NAME_WIDTH: usize = 27;

/// The most bytes a status line holds, with both pids of twenty digits and times of up to three years.
const LINE_MAX: usize = 2 * (NAME_WIDTH + 1) + 12 + 2 * 21 + 6 * 12;

/// The most bytes that `ctl` reads as.
const CTL_MAX: usize = 20 + " note ".len() + proc::NOTE_LEN + 1;

/// The bytes of `regs`.
const REGISTERS_LEN: usize = size_of::<UserRegisters>();

/// The bytes of `fpregs`.
const FP_REGISTERS_LEN: usize = size_of::<FpState>();

/// The most bytes of a line of `segment`, with a count of twenty digits.
const SEGMENT_MAX: usize = 6 + 1 + 1 + 2 * 17 + 21 + 1;

/// The most bytes of a line of `fd` before the name, with a tree, an offset and a connection of twenty
/// digits.
const DESCRIPTOR_MAX: usize = 3 + 3 + 2 + 21 + " ( )".len() + 16 + 11 + 3 + 6 + 21 + 21 + 1;

/// The bits of a qid path below the pid, which hold the [`File`].
const FILE_BITS: u32 = 5;

/// The files that only the root has, and their names.
const ROOT_FILES: [(File, &str); 2] = [(File::Crash, "crash"), (File::Broken, "broken")];

/// What there is for each process, by the low bits of its qid path, and the
/// [`ROOT_FILES`].
#[derive(Clone, Copy, PartialEq)]
enum File {
    Dir = 0,
    Status = 1,
    Ctl = 2,
    Args = 3,
    Note = 4,
    NoteGroup = 5,
    NoteId = 6,
    Registers = 7,
    Memory = 8,
    Segments = 9,
    Descriptors = 10,
    Text = 11,
    Crash = 12,
    Broken = 13,
    FpRegisters = 14,
    Space = 15,
    Call = 16,
    Members = 17,
}

impl File {
    /// Whether the file opens to read, and whether to write.
    fn ways(self) -> (bool, bool) {
        match self {
            File::Ctl | File::Crash | File::Broken => (true, true),
            File::Registers | File::FpRegisters | File::Memory => (true, true),
            File::Note | File::NoteGroup => (false, true),
            _ => (true, false),
        }
    }

    /// Whether only the process's user and the host's owner may open it.  Each read and write asks
    /// again, since the process may have another user than at the open, or the one that uses the
    /// file.
    fn is_private(self) -> bool {
        use File::*;
        !matches!(self, Dir | Status | Args | Space | Crash | Broken)
    }

    /// The name of one that only the root has.
    fn root_name(self) -> Option<&'static str> {
        ROOT_FILES.iter().find(|(file, _)| *file == self).map(|(_, name)| *name)
    }
}

/// The files of a process's directory and their names.
const FILES: [(File, &str); 15] = [
    (File::Status, "status"),
    (File::Ctl, "ctl"),
    (File::Args, "args"),
    (File::Note, "note"),
    (File::NoteGroup, "notepg"),
    (File::NoteId, "noteid"),
    (File::Registers, "regs"),
    (File::FpRegisters, "fpregs"),
    (File::Memory, "mem"),
    (File::Segments, "segment"),
    (File::Members, "members"),
    (File::Descriptors, "fd"),
    (File::Call, "syscall"),
    (File::Text, "text"),
    (File::Space, "ns"),
];

const _: () = assert!(
    FILES.len() + ROOT_FILES.len() < 1 << FILE_BITS,
    "a qid path has no room for another file"
);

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
        number => {
            let found = FILES.iter().chain(&ROOT_FILES).find(|(file, _)| *file as u64 == number);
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

/// Whether `chan` names the root.
fn is_root(chan: &Chan) -> bool {
    chan.qid() == root_qid()
}

/// Read the crashes from `offset` on into `buf`, and return how much.
#[inline(never)]
fn read_crashes(offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let mut lines = Lines::new(offset, buf);
    let _ = crash::all()?.iter().try_for_each(|crash| write!(lines, "{crash}"));
    Ok(lines.len())
}

/// The name of the directory of the process `pid`.
fn dir_name(pid: Pid) -> crate::Result<Name> {
    Name::new(Text::<{ dev::NAME_MAX }>::format(format_args!("{pid}")).as_bytes())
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
        State::Stopped => "Stopped",
        State::Broken => "Broken",
        State::Dead => "Dead",
        State::Zombie => "Zombie",
    }
}

/// The status line of `info`, whose name and user are filled up by their bytes and not their
/// characters.
fn status_line(info: &proc::Info) -> Text<LINE_MAX> {
    let name = info.name(NAME_WIDTH);
    let owner = info.user.as_str();
    let (fill, owner_fill) = (NAME_WIDTH - name.len(), NAME_WIDTH - owner.len());
    let state = state_name(info.state);
    let (pid, parent) = (info.pid, info.parent);
    let [user, system, real] = info.times.own.in_ms();
    let [their_user, their_system, their_real] = info.times.children.in_ms();
    Text::format(format_args!(
        "{name}{0:fill$} {owner}{0:owner_fill$} {state:<11} {pid:>11} {parent:>11} \
         {user:>11} {system:>11} {real:>11} \
         {their_user:>11} {their_system:>11} {their_real:>11}\n",
        ""
    ))
}

/// What the `ctl` of the process `pid` reads as.
#[inline(never)]
fn ctl_line(pid: Pid) -> crate::Result<Text<CTL_MAX>> {
    Ok(match proc::stop_reason(pid)? {
        None => Text::format(format_args!("{pid}\n")),
        Some(Reason::Pending) => Text::format(format_args!("{pid} pending\n")),
        Some(Reason::Breakpoint) => Text::format(format_args!("{pid} breakpoint\n")),
        Some(Reason::Call) => Text::format(format_args!("{pid} syscall\n")),
        Some(Reason::CallDone) => Text::format(format_args!("{pid} syscall done\n")),
        Some(Reason::Step) => Text::format(format_args!("{pid} step\n")),
        Some(Reason::Asked) => Text::format(format_args!("{pid} stop\n")),
        Some(Reason::Exec) => Text::format(format_args!("{pid} hang\n")),
        Some(Reason::Note(note)) => {
            Text::format(format_args!("{pid} note {}\n", note.first_line()))
        }
        Some(Reason::Broken(why)) => Text::format(format_args!("{pid} broken {why}\n")),
    })
}

/// Read the `syscall` of the process `pid` at `offset` into `buf`.
#[inline(never)]
fn read_call(pid: Pid, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let Some(traced) = proc::traced(pid)? else { return Ok(0) };
    let mut lines = Lines::new(offset, buf);
    _ = writeln!(lines, "{}", CallText(&traced));
    Ok(lines.len())
}

/// Read the `members` of the memory `space` at `offset` into `buf`.
#[inline(never)]
fn read_members(space: Option<SpaceId>, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let mut lines = Lines::new(offset, buf);
    _ = proc::members(space)?.iter().try_for_each(|pid| writeln!(lines, "{pid}"));
    Ok(lines.len())
}

/// Read the `regs` of the process `pid` at `offset` into `buf`.
#[inline(never)]
fn read_registers(pid: Pid, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let mut bytes = [0; REGISTERS_LEN];
    for (slot, register) in bytes.as_chunks_mut().0.iter_mut().zip(proc::registers(pid)?) {
        *slot = register.to_le_bytes();
    }
    Ok(dev::read_at(&bytes, offset, buf))
}

/// Read the `fpregs` of the process `pid` at `offset` into `buf`.
#[inline(never)]
fn read_fp_registers(pid: Pid, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let state = proc::fp_registers(pid)?;
    let mut bytes = [0; FP_REGISTERS_LEN];
    for (i, slot) in bytes.as_chunks_mut().0.iter_mut().enumerate() {
        *slot = state.word(i).to_le_bytes();
    }
    Ok(dev::read_at(&bytes, offset, buf))
}

/// The `N` words that a write of `buf` at `offset` has, which must be all of a file.
fn whole<const N: usize>(offset: u64, buf: &[u8]) -> crate::Result<[u64; N]> {
    let (words, rest) = buf.as_chunks();
    if offset != 0 || words.len() != N || !rest.is_empty() {
        return Err(ERR_BADARG);
    }
    Ok(core::array::from_fn(|i| u64::from_le_bytes(words[i])))
}

/// Write `buf`, at `offset`, to the `regs` of the process `pid`.
#[inline(never)]
fn write_registers(pid: Pid, offset: u64, buf: &[u8]) -> crate::Result<()> {
    proc::set_registers(pid, &whole(offset, buf)?)
}

/// Write `buf`, at `offset`, to the `fpregs` of the process `pid`.
#[inline(never)]
fn write_fp_registers(pid: Pid, offset: u64, buf: &[u8]) -> crate::Result<()> {
    proc::set_fp_registers(pid, &FpState::from_words(&whole(offset, buf)?))
}

/// The memory that the open file `chan` is of.
fn space_of(chan: &Chan) -> Option<SpaceId> {
    match chan.private() {
        Private::Memory(space) => space,
        _ => None,
    }
}

/// The address that `offset` in `mem` is.
fn address(offset: u64) -> crate::Result<usize> {
    usize::try_from(offset).map_err(|_| dev::ERR_BADADDR)
}

/// The line for `segment`, whose memory has `holders`.
fn segment_line(segment: &Segment, holders: usize) -> Text<SEGMENT_MAX> {
    let kind = match segment.kind {
        Kind::Text => "Text",
        Kind::Data => "Data",
        Kind::Bss => "Bss",
        Kind::Stack => "Stack",
        Kind::Thread => "Thread",
        Kind::Shared => "Shared",
    };
    let mark = if segment.perms.write { ' ' } else { 'R' };
    let (base, top) = (segment.base, segment.top);
    Text::format(format_args!("{kind:<6} {mark} {base:016x} {top:016x} {holders:>4}\n"))
}

/// Read the `segment` of the process `pid` at `offset` into `buf`.
#[inline(never)]
fn read_segments(pid: Pid, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let mut lines = Lines::new(offset, buf);
    for (segment, holders) in proc::segments(pid)? {
        lines.add(segment_line(&segment, holders));
    }
    Ok(lines.len())
}

/// What a line of `fd` has for the descriptor `fd`, which names `chan`, before the name.
fn descriptor_text(fd: usize, chan: &Chan) -> Text<DESCRIPTOR_MAX> {
    let access = match (chan.check_readable(), chan.check_writable()) {
        (Ok(()), Ok(())) => "rw",
        (Ok(()), _) => "r",
        _ => "w",
    };
    let Place { dev, instance, qid } = chan.place();
    let letter = dev::DEVICES[dev].letter as char;
    let (path, version, ty, offset) = (qid.path, qid.version, qid.ty, chan.offset());
    let connection = devmnt::session_number(chan);
    let iounit = devmnt::limit(chan).map_or(IOUNIT, |limit| limit.min(IOUNIT));
    Text::format(format_args!(
        "{fd:>3} {access:<2} {letter} {instance:>4} ({path:016x} {version} {ty:02x}) \
         {iounit:>5} {offset:>8} {connection:>4} "
    ))
}

/// Read the `fd` of the process `pid` at `offset` into `buf`.  The Chans that it is made from
/// drop here, with no lock held.
#[inline(never)]
fn read_files(pid: Pid, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let proc::Files { dir, descriptors } = proc::files(pid)?;
    let mut lines = Lines::new(offset, buf);
    if let Some(dir) = dir {
        lines.add_bytes(dir.name());
        lines.add_bytes(b"\n");
    }
    if let Some(descriptors) = descriptors {
        for (fd, chan) in descriptors.chans().iter().enumerate() {
            if let Some(chan) = chan {
                lines.add_bytes(descriptor_text(fd, chan).as_bytes());
                lines.add_bytes(chan.name());
                lines.add_bytes(b"\n");
            }
        }
    }
    Ok(lines.len())
}

/// Add ` ` and `name`, quoted if `rc` would take a byte of it for anything else.
fn add_name(lines: &mut Lines, name: &[u8]) {
    let is_plain = |byte: &u8| byte.is_ascii_alphanumeric() || b"/._-+:,%@".contains(byte);
    if !name.is_empty() && name.iter().all(is_plain) {
        lines.add_bytes(b" ");
        return lines.add_bytes(name);
    }
    lines.add_bytes(b" '");
    for (at, part) in name.split(|&byte| byte == b'\'').enumerate() {
        if at > 0 {
            lines.add_bytes(b"''");
        }
        lines.add_bytes(part);
    }
    lines.add_bytes(b"'");
}

/// Read the `ns` of the process `pid` at `offset` into `buf`.  All Chans that it is made from drop
/// here, with no lock held.
#[inline(never)]
fn read_space(pid: Pid, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let proc::Surroundings { space, dir } = proc::surroundings(pid)?;
    let mut lines = Lines::new(offset, buf);
    let binds = space.map_or(Ok(Vec::new()), |space| space.binds())?;
    for bind in &binds {
        let origin = match bind.union() {
            Some(_) => None,
            None => devmnt::origin(bind.chan()),
        };
        lines.add_bytes(if origin.is_some() { b"mount" } else { b"bind" });
        lines.add_bytes(match (bind.order, bind.is_creator) {
            (Order::Replace, false) => b"",
            (Order::Replace, true) => b" -c",
            (Order::Before, false) => b" -b",
            (Order::Before, true) => b" -bc",
            (Order::After, false) => b" -a",
            (Order::After, true) => b" -ac",
        });
        match origin {
            Some((conn, aname)) => {
                match devsrv::name_of(&conn) {
                    Some(name) => {
                        let path = Text::<{ "/srv/".len() + dev::NAME_MAX }>::format(format_args!(
                            "/srv/{}",
                            name.as_str()
                        ));
                        add_name(&mut lines, path.as_bytes());
                    }
                    None => add_name(&mut lines, conn.name()),
                }
                add_name(&mut lines, bind.old());
                if !aname.is_empty() {
                    add_name(&mut lines, aname);
                }
            }
            None => {
                add_name(&mut lines, bind.union().unwrap_or(bind.chan().name()));
                add_name(&mut lines, bind.old());
            }
        }
        lines.add_bytes(b"\n");
    }
    if let Some(dir) = dir {
        lines.add_bytes(b"cd");
        add_name(&mut lines, dir.name());
        lines.add_bytes(b"\n");
    }
    Ok(lines.len())
}

impl Dev for Processes {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(dev::ERR_BADSPEC) }
    }

    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        if is_root(dir) {
            let is_it = |(_, name): &&(File, &str)| name.as_bytes() == elem;
            if let Some((file, _)) = ROOT_FILES.iter().find(is_it) {
                return Ok(qid_of(0, *file).into());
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
        if let Some(name) = file.root_name() {
            return dev::record_of(dev::PROC, chan.qid(), name).encode(buf);
        }
        proc::info(pid)?;
        let dir = dir_name(pid)?;
        let name = FILES.iter().find(|(other, _)| *other == file).map_or(dir.as_str(), |f| f.1);
        dev::record_of(dev::PROC, chan.qid(), name).encode(buf)
    }

    fn owner(&self, qid: Qid) -> Owner {
        proc::owner_of(file_at(qid).0).map_or(Owner::Host, Owner::Maker)
    }

    /// Everybody can see what runs, with which arguments and in which name space, and the process's
    /// user and the host's owner all else.
    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        let (pid, file) = file_at(qid);
        if pid != 0 && file != File::Dir {
            proc::info(pid)?;
        }
        Ok(match file {
            File::Dir => 0o555,
            File::Crash | File::Broken => 0o644,
            file if !file.is_private() => 0o444,
            file => match file.ways() {
                (true, true) => 0o660,
                (true, false) => 0o440,
                _ => 0o220,
            },
        })
    }

    /// Open each file the way it goes.  A create of one that is written
    /// comes here with [`OTRUNC`], and there is nothing to truncate.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if !is_root(&chan) {
            let (pid, file) = file_of(&chan);
            if file.root_name().is_none() {
                proc::info(pid)?;
            }
            let (is_read, is_written) = file.ways();
            let is_open = match mode & !OTRUNC {
                OREAD => is_read && mode == OREAD,
                OWRITE => is_written,
                ORDWR => is_read && is_written,
                _ => false,
            };
            if !is_open {
                return Err(ERR_BADARG);
            }
            if matches!(file, File::Memory | File::Members) {
                chan.set_private(Private::Memory(proc::space_of(pid)?));
            }
            return Ok(chan);
        }
        if mode == OREAD { Ok(chan) } else { Err(ERR_BADARG) }
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if is_root(chan) {
            let pids = proc::pids()?.into_iter();
            type Number = Text<20>;
            let files = ROOT_FILES
                .iter()
                .map(|&(file, text)| (0, file, Number::format(format_args!("{text}"))));
            let dirs = pids.map(|pid| (pid, File::Dir, Number::format(format_args!("{pid}"))));
            let entries = files.chain(dirs).map(|(pid, file, name)| (qid_of(pid, file), name, 0));
            return dev::read_records_with_len(dev::PROC, offset, buf, entries);
        }
        let (pid, file) = file_of(chan);
        if file.is_private() && file != File::Members {
            dev::check(self, chan.qid(), 4)?;
        }
        match file {
            File::Dir => {
                proc::info(pid)?;
                let files = FILES.map(|(file, name)| (qid_of(pid, file), name));
                dev::read_records(dev::PROC, offset, buf, &files)
            }
            File::Crash => read_crashes(offset, buf),
            File::Broken => {
                let limit = Text::<21>::format(format_args!("{}\n", proc::broken_limit()));
                Ok(dev::read_at(limit.as_bytes(), offset, buf))
            }
            File::Status => {
                Ok(dev::read_at(status_line(&proc::info(pid)?).as_bytes(), offset, buf))
            }
            File::Args => Ok(dev::read_at(proc::args(pid)?.as_bytes(), offset, buf)),
            File::NoteId => {
                let group = Text::<20>::format(format_args!("{}", note::group(pid)?));
                Ok(dev::read_at(group.as_bytes(), offset, buf))
            }
            File::Registers => read_registers(pid, offset, buf),
            File::FpRegisters => read_fp_registers(pid, offset, buf),
            File::Memory => proc::read_memory(pid, space_of(chan), address(offset)?, buf),
            File::Segments => read_segments(pid, offset, buf),
            File::Members => read_members(space_of(chan), offset, buf),
            File::Descriptors => read_files(pid, offset, buf),
            File::Space => read_space(pid, offset, buf),
            File::Call => read_call(pid, offset, buf),
            File::Text => dev::read(&*proc::text_file(pid)?, offset, buf),
            File::Ctl => Ok(dev::read_at(ctl_line(pid)?.as_bytes(), offset, buf)),
            File::Note | File::NoteGroup => Err(ERR_UNSUPPORTED),
        }
    }

    /// Send the note in `buf`, change the registers or the memory to it, or do what the message in
    /// it says to the process, which is looked up again in the hold that does it.  A message that
    /// waits for a stop returns after it.
    fn write(&self, chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
        let (pid, file) = file_of(chan);
        if file == File::Crash {
            if buf.trim_ascii() != b"clear" {
                return Err(ERR_BADCTL);
            }
            crash::clear();
            return Ok(buf.len());
        }
        if file == File::Broken {
            let number = core::str::from_utf8(buf.trim_ascii()).ok().and_then(|n| n.parse().ok());
            proc::set_broken_limit(number.ok_or(ERR_BADARG)?)?;
            return Ok(buf.len());
        }
        dev::check(self, chan.qid(), 2)?;
        match file {
            File::Note => note::post(pid, &Note::new(buf)?)?,
            File::NoteGroup => note::post_group(pid, &Note::new(buf)?)?,
            File::Registers => write_registers(pid, offset, buf)?,
            File::FpRegisters => write_fp_registers(pid, offset, buf)?,
            File::Memory => return proc::write_memory(pid, space_of(chan), address(offset)?, buf),
            _ => match buf.trim_ascii() {
                b"kill" => proc::kill(pid)?,
                b"stop" => proc::stop(pid)?,
                b"waitstop" => proc::wait_stopped(pid)?,
                b"start" => proc::start(pid)?,
                b"startstop" => proc::start_and_wait(pid)?,
                b"stopall" => proc::stop_all(pid)?,
                b"startall" => proc::start_all(pid)?,
                b"startstopall" => proc::start_all_and_wait(pid)?,
                b"step" => proc::step(pid)?,
                b"startsyscall" => proc::trace(pid)?,
                b"hang" => proc::set_hang(pid, true)?,
                b"nohang" => proc::set_hang(pid, false)?,
                _ => return Err(ERR_BADCTL),
            },
        }
        Ok(buf.len())
    }
}

#[cfg(test)]
mod tests {
    use crate::syscall::{MAFTER, MBEFORE, MCREATE};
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
        ERR_GONE, ERR_NO_REGISTERS, ERR_NO_TEXT, ERR_NOT_STOPPED, ERR_REPLACED, ERR_RUNNING, NPROC,
        end_for_test, is_killed_for_test, kproc, lock_for_test, reset_for_test, run_for_test, up,
        with_table,
    };
    use crate::segment::{Perms, USTACK_SIZE, USTKTOP};
    use crate::syscall::{OEXEC, ORCLOSE};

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
                "maker                       r9                          Ready                 1           0           0           0           0           0           0           0\n"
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
            assert_eq!(line.len(), 164);
            assert_eq!(line[28..56], format!("{:<28}", "r9"));
            assert_eq!(line[..28], format!("{}  ", "n".repeat(26)));
            assert_eq!(line[56..68], format!("{word}    "));
            assert_eq!(line[68..92], format!("{pid:>11} {maker:>11} "));
            assert_eq!(line[92..], format!("{}\n", ["          0"; 6].join(" ")));
        }
        let short = child("\u{e9}");
        let line = contents(&format!("{short}/status")).expect("it reads");
        assert_eq!((line.len(), &line[..3], &line[56..61]), (164, "\u{e9} ", "Ready"));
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
        assert_eq!(line[68..], numbers);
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
        assert_eq!(listing(""), ["crash", "broken", "1", "2", "3", "4"]);
        end_for_test(pids[1]);
        assert!(with_table(|table| table.slot_of(pids[1]).is_some()));
        assert_eq!(listing(""), ["crash", "broken", "1", "2", "4"]);
        for pid in &listing("")[2..] {
            assert_eq!(listing(pid), FILES.map(|(_, name)| name));
        }
        for _ in 3..NPROC - 1 {
            child("filler");
        }
        assert_eq!(listing("").len(), NPROC + 1);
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
        for want in ["crash".to_string(), "broken".to_string()]
            .into_iter()
            .chain((1..=12).map(|pid| pid.to_string()))
        {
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

    /// The address of the data of [`sleeper`], two pages, and of its text, one.
    const DATA: usize = 0x2_0000;
    const TEXT: usize = 0x1_0000;

    /// Have the process `pid` be asleep, in its program before, and no CPU have it.
    fn make_still(pid: Pid) {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("it has a slot");
            table.procs[idx].be_still_for_test();
        });
    }

    /// A process that is still, whose data is the bytes 0 to 250 over and over and whose text is
    /// not mapped.
    fn sleeper() -> Pid {
        let aspace = crate::arch::aspace_make().expect("a space");
        let mut segments = crate::segment::Segments::new();
        for (kind, base, len) in [(Kind::Text, TEXT, 4096), (Kind::Data, DATA, 8192)] {
            let perms = Perms::of(kind);
            segments.push(Segment::new(kind, base, base + len, perms)).expect("there is room");
        }
        segments.push(Segment::new(Kind::Bss, 0x2_2000, 0x2_2000, Perms::of(Kind::Bss))).unwrap();
        assert!(crate::arch::aspace_map(aspace, DATA, 8192, Perms::of(Kind::Data)));
        assert!(crate::arch::aspace_copy_in(aspace, DATA, &pattern(0, 8192)));
        let pid = crate::proc::uproc("sleeper", aspace, segments, 0, 0, None);
        make_still(pid);
        pid
    }

    /// `len` bytes of the data of [`sleeper`] from `start` on.
    fn pattern(start: usize, len: usize) -> Vec<u8> {
        (start..start + len).map(|i| (i % 251) as u8).collect()
    }

    /// Registers and memory are read only while the process is asleep and no CPU has it, and the
    /// registers only when it has been in its program.
    #[test]
    fn only_a_process_that_is_still_is_read() {
        let (_guard, maker) = setup();
        let pid = sleeper();
        let read = |pid, file, offset| {
            let file = open(&format!("{pid}/{file}"), OREAD).expect("it opens");
            dev::read(&file, offset, &mut [0; 8])
        };
        let both = |pid| [read(pid, "regs", 0), read(pid, "mem", DATA as u64)];
        assert_eq!(both(pid), [Ok(8); 2]);
        for state in [State::Ready, State::Running] {
            set_state(pid, state);
            assert_eq!(both(pid), [Err(ERR_RUNNING); 2]);
        }
        set_state(pid, State::Sleeping);
        crate::proc::set_cpu_for_test(pid, Some(1));
        assert_eq!(both(pid), [Err(ERR_RUNNING); 2]);
        crate::proc::set_cpu_for_test(pid, None);
        assert_eq!(both(pid), [Ok(8); 2]);
        assert_eq!(both(maker), [Err(ERR_RUNNING); 2]);

        let fresh = child("fresh");
        set_state(fresh, State::Sleeping);
        assert_eq!(both(fresh), [Err(ERR_NO_REGISTERS), Err(dev::ERR_BADADDR)]);
        let kernel = kproc("kernel", |_| {}, 0);
        set_state(kernel, State::Sleeping);
        assert_eq!(both(kernel), [Err(ERR_NO_REGISTERS), Err(dev::ERR_BADADDR)]);
        end_for_test(pid);
        assert_eq!(walk(&format!("{pid}/mem")).err(), Some(ERR_GONE));
    }

    /// `regs` is 34 words, and a part of it can be read.
    #[test]
    fn the_registers_are_words() {
        let (_guard, _maker) = setup();
        let regs = open(&format!("{}/regs", sleeper()), OREAD).expect("it opens");
        let mut buf = [0; 300];
        assert_eq!(dev::read(&regs, 0, &mut buf), Ok(272));
        let word = |i: usize| u64::from_le_bytes(buf[i * 8..][..8].try_into().unwrap());
        assert!((0..34).all(|i| word(i) == word(0) + i as u64));
        let mut part = [0; 16];
        assert_eq!((dev::read(&regs, 260, &mut part), &part[..12]), (Ok(12), &buf[260..272]));
        assert_eq!(dev::read(&regs, 272, &mut part), Ok(0));
    }

    /// The registers are written whole or not at all, and read back as they were written: the
    /// status register comes before the control register.  `mem` is written by address.
    #[test]
    fn a_stopped_process_is_written() {
        let (_guard, _maker) = setup();
        let pid = sleeper();
        set_state(pid, State::Stopped);
        for (name, len) in [("regs", 272), ("fpregs", 528)] {
            let file = open(&format!("{pid}/{name}"), ORDWR).expect("it opens");
            let new = pattern(3, len);
            assert_eq!(dev::write(&file, 8, &new), Err(ERR_BADARG));
            for wrong in [len - 8, len - 1, len + 1, len + 8] {
                assert_eq!(dev::write(&file, 0, &pattern(0, wrong)), Err(ERR_BADARG));
            }
            assert_eq!(dev::write(&file, 0, &new), Ok(len));
            let mut buf = [0; 600];
            assert_eq!(dev::read(&file, 0, &mut buf), Ok(len));
            assert_eq!(buf[..len], new);
        }
        let mem = open(&format!("{pid}/mem"), ORDWR).expect("it opens");
        assert_eq!(dev::write(&mem, DATA as u64 + 8190, b"abc"), Ok(2));
        let mut buf = [0; 4];
        assert_eq!(dev::read(&mem, DATA as u64 + 8188, &mut buf), Ok(4));
        assert_eq!(buf[..], [&pattern(8188, 2)[..], b"ab"].concat());
        set_state(pid, State::Sleeping);
        assert_eq!(dev::write(&mem, DATA as u64, b"abc"), Err(ERR_NOT_STOPPED));
    }

    /// `mem` is read by address, over the end of a page, up to the end of a segment, and
    /// nowhere else.  A page that isn't mapped fails.
    #[test]
    fn memory_is_read_by_address() {
        let (_guard, _maker) = setup();
        let mem = open(&format!("{}/mem", sleeper()), OREAD).expect("it opens");
        let read = |at: usize, len| {
            let mut buf = std::vec![0; len];
            dev::read(&mem, at as u64, &mut buf).map(|n| buf[..n].to_vec())
        };
        assert_eq!(read(DATA, 8192), Ok(pattern(0, 8192)));
        assert_eq!(read(DATA + 4090, 20), Ok(pattern(4090, 20)));
        assert_eq!(read(DATA + 5000, 8192), Ok(pattern(5000, 3192)));
        assert_eq!(read(DATA + 8191, 9), Ok(pattern(8191, 1)));
        assert_eq!(read(DATA, 0), Ok(Vec::new()));
        for at in [0, DATA - 1, DATA + 8192, TEXT, usize::MAX, usize::MAX - 4] {
            assert_eq!(read(at, 9), Err(dev::ERR_BADADDR), "{at:#x}");
        }
    }

    /// `syscall` is empty without a trace.  It has a path and what is read or written in quotes, as
    /// much as there is and as is shown, and after an exec no memory, which is another program's.
    #[test]
    fn a_call_shows_its_memory() {
        let (_guard, _maker) = setup();
        let pid = sleeper();
        let name = format!("{pid}/syscall");
        assert_eq!(contents(&name), Ok(String::new()));
        set_state(pid, State::Stopped);
        let space = proc::space_of(pid).expect("it lives");
        assert_eq!(proc::write_memory(pid, space, DATA, &[b'x'; 200]), Ok(200));
        assert_eq!(proc::write_memory(pid, space, DATA, b"/a\"\n"), Ok(4));
        let at = DATA as u64;
        let done = |result| Some((result, 9));
        let shown = |number, args, ended| {
            let call = proc::Call { ended, ..proc::Call::new(number, args, 0) };
            proc::set_call_for_test(pid, call);
            let text = contents(&name).expect("it reads");
            text.split_once(" 0x0 ").expect("an address").1.to_string()
        };
        let x = |count| "x".repeat(count);
        assert_eq!(shown(22, [at, 3, 0, 0, 0, 0], None), "\"/a\\\"\"\n");
        assert_eq!(shown(22, [at, 97, 0, 0, 0, 0], None), format!("\"/a\\\"\\n{}\"...\n", x(92)));
        let read = [3, at + 4, 90, 0, 0, 0];
        assert_eq!(shown(8, read, None), format!("3 {:#x} 90 0\n", at + 4));
        let start = format!("3 {:#x} \"", at + 4);
        assert_eq!(shown(8, read, done(5)), format!("{start}xxxxx\" 90 0 = 5 \"\" 0 9\n"));
        assert_eq!(shown(9, read, None), format!("{start}{}\"... 90 0\n", x(32)));
        assert!(
            shown(8, read, done(u64::MAX)).starts_with(&format!("3 {:#x} 90 0 = -1 \"", at + 4))
        );
        let exec = [at, 3, at, 1, 0, 0];
        assert_eq!(shown(17, exec, None), format!("\"/a\\\"\" {at:#x} 1\n"));
        assert_eq!(shown(17, exec, done(1)), format!("{at:#x} 3 {at:#x} 1 = 1 \"\" 0 9\n"));
    }

    /// A read stops at the end of a segment that ends within a page, and at the start of the next
    /// one, and does not touch the memory of a device.
    #[test]
    fn a_read_keeps_to_one_segment() {
        let (_guard, maker) = setup();
        let aspace = crate::proc::current_aspace().expect("a space");
        let mut segments = crate::segment::Segments::new();
        for (kind, base, top) in [
            (Kind::Data, DATA, DATA + 4096),
            (Kind::Bss, 0x2_1000, 0x2_1100),
            (Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP),
        ] {
            segments.push(Segment::new(kind, base, top, Perms::of(kind))).expect("there is room");
        }
        assert!(crate::arch::aspace_map(aspace, DATA, 8192, Perms::of(Kind::Data)));
        crate::proc::set_segments_for_test(segments);
        let file = Chan::new(dev::FB, Qid { path: 1, version: 0, ty: 0 }, b"/dev/fb");
        let range = crate::mem::PhysRange::with_len(0x100_0000, 4096);
        let memory = crate::shared::Shared::device([Some(range), None], file.expect("a Chan"));
        let device = crate::proc::attach(memory.expect("there is memory"), false).expect("room");
        make_still(maker);
        let mem = open(&format!("{maker}/mem"), OREAD).expect("it opens");
        let read = |at: usize| dev::read(&mem, at as u64, &mut [0; 8192]);
        assert_eq!([DATA, DATA + 4000, 0x2_1000, 0x2_10ff].map(read), [4096, 96, 256, 1].map(Ok));
        assert_eq!([0x2_1100, device].map(read), [Err(dev::ERR_BADADDR); 2]);
    }

    /// After an exec there are no registers until the new program has run, and none are left for
    /// the next process in the slot.
    #[test]
    fn a_new_program_has_no_registers() {
        let (_guard, maker) = setup();
        let regs = |pid| {
            let regs = open(&format!("{pid}/regs"), OREAD).expect("it opens");
            dev::read(&regs, 0, &mut [0; 8])
        };
        make_still(maker);
        assert_eq!(regs(maker), Ok(8));
        crate::proc::free_replaced(crate::proc::replace_image(
            crate::proc::Loaded {
                space: crate::proc::new_space_for_test(),
                file: None,
                entry: 0,
                sp: 0,
                argc: 0,
                argv: 0,
                args: proc::Args::join(&[]),
            },
            b"new",
            b"/bin/new",
            None,
        ));
        assert_eq!(regs(maker), Err(ERR_NO_REGISTERS));

        let slot = |pid| with_table(|table| table.slot_of(pid));
        let first = sleeper();
        let old = slot(first);
        end_for_test(first);
        set_state(maker, State::Running);
        crate::proc::wait(first).expect("it ended");
        let next = child("next");
        assert_eq!(slot(next), old);
        set_state(next, State::Sleeping);
        assert_eq!(regs(next), Err(ERR_NO_REGISTERS));
    }

    /// An open `mem` is of the memory at its open.  After an exec it fails, for a write too, and a
    /// new one has the new memory.  One of a process that has ended fails as all its files do.
    #[test]
    fn an_open_memory_does_not_go_on_to_the_next_program() {
        let (_guard, maker) = setup();
        let pid = sleeper();
        let open = || open(&format!("{pid}/mem"), ORDWR).expect("it opens");
        let read = |mem: &Chan| dev::read(mem, DATA as u64, &mut [0; 8]);
        let mem = open();
        assert_eq!(read(&mem), Ok(8));

        crate::proc::tests::set_running(pid);
        let new = crate::proc::Loaded {
            space: crate::proc::new_space_for_test(),
            file: None,
            entry: 0,
            sp: 0,
            argc: 0,
            argv: 0,
            args: proc::Args::join(&[]),
        };
        crate::proc::free_replaced(crate::proc::replace_image(new, b"new", b"/bin/new", None));
        crate::proc::tests::set_running(maker);
        set_state(pid, State::Sleeping);
        assert_eq!(read(&mem), Err(ERR_REPLACED));
        assert_eq!(read(&open()), Err(dev::ERR_BADADDR));
        set_state(pid, State::Stopped);
        assert_eq!(dev::write(&mem, DATA as u64, b"x"), Err(ERR_REPLACED));

        end_for_test(pid);
        assert_eq!(read(&mem), Err(ERR_GONE));
    }

    /// A process that goes on or ends wherever a read of its memory can be cut into leaves the
    /// read with whole pages, or an error when it has none.
    #[test]
    fn a_read_ends_where_the_process_goes_on() {
        let (_guard, _maker) = setup();
        for ends in [false, true] {
            let mut lens = Vec::new();
            for after in 0.. {
                let pid = sleeper();
                let mem = open(&format!("{pid}/mem"), OREAD).expect("it opens");
                let other = move || {
                    if ends { end_for_test(pid) } else { set_state(pid, State::Ready) }
                };
                let mut buf = std::vec![0; 8192];
                let (read, cut) =
                    preempt_after(after, other, || dev::read(&mem, DATA as u64, &mut buf));
                match read {
                    Ok(n) => assert_eq!(buf[..n], pattern(0, n)),
                    Err(err) => assert_eq!(err, if ends { ERR_GONE } else { ERR_RUNNING }),
                }
                lens.push(read.unwrap_or(0));
                if !cut {
                    break;
                }
                if ends {
                    crate::proc::wait(pid).expect("it ended");
                } else {
                    end_for_test(pid);
                    crate::proc::wait(pid).expect("it ended");
                }
            }
            for len in [0, 4096, 8192] {
                assert!(lens.contains(&len), "{lens:?}");
            }
        }
    }

    /// A line for each segment, an empty one too, and what is attached last.  A segment is
    /// counted by its holders.
    #[test]
    fn segments_are_lines() {
        let (_guard, maker) = setup();
        let pid = sleeper();
        let own = "Text   R 0000000000010000 0000000000011000    1\n\
                   Data     0000000000020000 0000000000022000    1\n\
                   Bss      0000000000022000 0000000000022000    1\n";
        assert_eq!(contents(&format!("{pid}/segment")).as_deref(), Ok(own));

        let mut segments = crate::segment::Segments::new();
        let perms = Perms::of(Kind::Stack);
        let (base, top) = (USTKTOP - USTACK_SIZE, USTKTOP);
        segments.push(Segment::new(Kind::Stack, base, top, perms)).expect("there is room");
        crate::proc::set_segments_for_test(segments);
        let memory = crate::shared::Shared::new(4096).expect("there is memory");
        let at = crate::proc::attach(Arc::clone(&memory), false).expect("it is attached");
        let want = format!(
            "Stack    {base:016x} {top:016x}    1\nShared R {at:016x} {:016x}    2\n",
            at + 4096
        );
        assert_eq!(contents(&format!("{maker}/segment")).as_ref(), Ok(&want));
        let file = open(&format!("{maker}/segment"), OREAD).expect("it opens");
        let mut part = [0; 10];
        assert_eq!(dev::read(&file, 45, &mut part), Ok(10));
        assert_eq!(part[..], want.as_bytes()[45..55]);
        let kernel = kproc("kernel", |_| {}, 0);
        assert_eq!(contents(&format!("{kernel}/segment")).as_deref(), Ok(""));

        let widest = Segment::new(Kind::Shared, usize::MAX, usize::MAX, perms);
        assert_eq!(segment_line(&widest, usize::MAX).as_bytes().len(), SEGMENT_MAX);
    }

    /// `fd` has the current directory and each descriptor, how it is open and where it is, and
    /// reads in pieces.  Nothing is left of the references the read took.
    #[test]
    fn descriptors_are_lines() {
        let (_guard, maker) = setup();
        let group = crate::proc::current_fds().expect("a group");
        let ns = crate::proc::current_ns();
        let file = crate::namespace::create(&ns, b"/env/v", ORDWR, 0).expect("it is made");
        file.write_next(b"abc").expect("it writes");
        let null = crate::namespace::lookup(&ns, b"/dev/null", true).expect("it is there");
        let null = dev::open(null, OWRITE).expect("it opens");
        group.alloc(&null, false).expect("a free slot");
        group.dup(0, 12).expect("a free slot");
        group.alloc(&file, true).expect("a free slot");
        group.close(0).expect("it is open");
        let line = |fd, access, letter, chan: &Chan, offset| {
            let qid = chan.qid();
            format!(
                "{fd:>3} {access:<2} {letter}    0 ({:016x} {} {:02x})  8192 {offset:>8}    0 {}\n",
                qid.path,
                qid.version,
                qid.ty,
                String::from_utf8_lossy(chan.name())
            )
        };
        let want = [line(1, "rw", 'e', &file, 3), line(12, "w", 'c', &null, 0)].concat();
        let want = format!("/\n{want}");
        let held = [&file, &null].map(Arc::strong_count);
        assert_eq!(contents(&format!("{maker}/fd")).as_ref(), Ok(&want));
        let chan = open(&format!("{maker}/fd"), OREAD).expect("it opens");
        let mut got = Vec::new();
        let mut buf = [0; 7];
        while let n @ 1.. = chan.read_next(&mut buf).expect("it reads") {
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got, want.as_bytes());
        assert_eq!([&file, &null].map(Arc::strong_count), held);
        let kernel = kproc("kernel", |_| {}, 0);
        assert_eq!(contents(&format!("{kernel}/fd")).as_deref(), Ok(""));

        let qid = Qid { path: u64::MAX, version: u32::MAX, ty: u8::MAX };
        let wide = Chan::new(dev::DEVICES.len() - 1, qid, b"x").expect("there is memory");
        assert!(descriptor_text(63, &wide).as_bytes().ends_with(b" 8192        0    0 "));
    }

    /// `ns` has the binds and the current directory, quoted for `rc`, and reads in pieces.  Nothing
    /// is left of the references the read took, and a kernel process has none.
    #[test]
    fn a_name_space_is_a_script() {
        let (_guard, maker) = setup();
        let ns = crate::proc::current_ns();
        let find = |path: &[u8]| crate::namespace::lookup(&ns, path, false).expect("it is there");
        let odd = Chan::new(dev::ROOT, find(b"/bin").qid(), b"/it's a").expect("there is memory");
        let start = contents(&format!("{maker}/ns")).expect("it reads");
        ns.bind(&find(b"#e"), &find(b"/mnt"), MBEFORE | MCREATE).expect("it binds");
        ns.bind(&odd, &find(b"/mnt"), MAFTER).expect("it binds");
        let held = Arc::strong_count(&odd);
        let want = "bind -bc '#e' /mnt\nbind -a '/it''s a' /mnt\ncd /\n";
        let want = [start.strip_suffix("cd /\n").expect("a directory"), want].concat();
        assert_eq!(contents(&format!("{maker}/ns")).as_ref(), Ok(&want));
        let in_pieces = || {
            let chan = open(&format!("{maker}/ns"), OREAD).expect("it opens");
            let mut got = Vec::new();
            let mut buf = [0; 7];
            while let n @ 1.. = chan.read_next(&mut buf).expect("it reads") {
                got.extend_from_slice(&buf[..n]);
            }
            String::from_utf8(got).expect("text")
        };
        assert_eq!(in_pieces(), want);
        assert_eq!(Arc::strong_count(&odd), held);

        let quoted = |name: &[u8]| {
            let mut buf = [0; 64];
            let mut lines = Lines::new(0, &mut buf);
            add_name(&mut lines, name);
            let len = lines.len();
            String::from_utf8(buf[..len].to_vec()).expect("text")
        };
        for byte in b' '..=b'~' {
            let name = [b'/', byte, b'a'];
            let text = core::str::from_utf8(&name).expect("text");
            let is_plain = byte.is_ascii_alphanumeric() || b"/._-+:,%@".contains(&byte);
            let want = if is_plain {
                format!(" {text}")
            } else {
                format!(" '{}'", text.replace('\'', "''"))
            };
            assert_eq!(quoted(&name), want);
        }
        assert_eq!(quoted(b""), " ''");
        ns.bind(&find(b"#s"), &find(b"/tmp"), MAFTER | MCREATE).expect("it binds");
        crate::proc::set_cwd(Arc::clone(&odd));
        let text = in_pieces();
        assert!(text.ends_with("\nbind -ac '#s' /tmp\ncd '/it''s a'\n"), "{text}");
        crate::proc::set_cwd(find(b"/"));
        let kernel = kproc("kernel", |_| {}, 0);
        assert_eq!(contents(&format!("{kernel}/ns")).as_deref(), Ok(""));
    }

    /// `text` reads the file that was executed, each open of it from the start, and it is closed when the last process that runs it has ended.
    #[test]
    fn the_text_is_the_file_that_runs() {
        let (_guard, maker) = setup();
        let ns = crate::proc::current_ns();
        assert_eq!(contents("1/text").err(), Some(ERR_NO_TEXT));
        let file = crate::namespace::create(&ns, b"/env/prog", ORDWR, 0).expect("it is made");
        file.write_next(b"program").expect("it writes");
        crate::proc::set_file_for_test(maker, Arc::clone(&file));
        let held = Arc::strong_count(&file);
        let forked = crate::proc::rfork(crate::syscall::RFPROC, 1).expect("a child");
        assert_eq!(Arc::strong_count(&file), held + 1);
        for pid in [maker, forked, forked] {
            assert_eq!(contents(&format!("{pid}/text")).as_deref(), Ok("program"));
        }
        assert_eq!(file.offset(), 7);
        end_for_test(forked);
        assert_eq!(Arc::strong_count(&file), held);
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
            for wrong in [&b""[..], b"\n", b"kil", b"killed", b"kill 1", b"KILL", b"stopp", b"\xff"]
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
        assert_eq!(dev::write(&ctl, 0, b"stop"), Err(ERR_PERM));
        assert!(!is_killed_for_test(kernel));
    }

    /// Each message for a debugger does what it says, and a read tells what became of it.
    #[test]
    fn ctl_stops_and_starts() {
        let (_guard, _maker) = setup();
        let pid = sleeper();
        let ctl = open(&format!("{pid}/ctl"), ORDWR).expect("it opens");
        let reads = || contents(&format!("{pid}/ctl")).expect("it reads");
        let write = |message: &[u8]| dev::write(&ctl, 0, message).map(|_| ());
        assert_eq!(reads(), format!("{pid}\n"));
        for message in ["stop", "waitstop\n"] {
            assert_eq!(write(message.as_bytes()), Ok(()));
            assert_eq!(reads(), format!("{pid} pending\n"));
        }
        assert_eq!(write(b"startstop"), Err(ERR_NOT_STOPPED));
        assert_eq!(write(b"start"), Ok(()));
        assert_eq!((reads(), write(b"start")), (format!("{pid}\n"), Err(ERR_NOT_STOPPED)));

        let long = [b'n'; 200];
        for (message, waits, state) in [(&b"stop"[..], false, "stop"), (b"hang", true, "hang")] {
            make_still(pid);
            assert_eq!(write(message), Ok(()));
            crate::proc::stop_for_test(pid, waits);
            assert_eq!(reads(), format!("{pid} {state}\n"));
            assert!(contents(&format!("{pid}/status")).expect("it reads").contains(" Stopped "));
            assert_eq!((write(b"stop"), write(b"nohang")), (Ok(()), Ok(())));
            assert_eq!(write(b"start"), Ok(()));
        }
        make_still(pid);
        note::post(pid, &Note::new(&long).expect("a note")).expect("it lives");
        crate::proc::wait_for_test(pid);
        crate::proc::stop_for_test(pid, false);
        assert_eq!(reads(), format!("{pid} note {}\n", "n".repeat(proc::NOTE_LEN)));
    }

    /// The files of notes open to write, as a create of one does too, `ctl`, the registers and the
    /// memory both ways, and the rest to read.
    #[test]
    fn each_file_opens_as_it_is_used() {
        let (_guard, _maker) = setup();
        let files = FILES.map(|(_, name)| format!("1/{name}"));
        for path in ["", "1"].into_iter().chain(files.iter().map(String::as_str)) {
            for mode in [OREAD, OWRITE, OWRITE | OTRUNC, ORDWR, OEXEC, OREAD | OTRUNC, ORCLOSE] {
                let is_right = match path {
                    "1/ctl" | "1/regs" | "1/fpregs" | "1/mem" => {
                        mode == OREAD || [OWRITE, ORDWR].contains(&(mode & !OTRUNC))
                    }
                    "1/note" | "1/notepg" => mode & !OTRUNC == OWRITE,
                    _ => mode == OREAD,
                };
                let is_dir = path.len() < 2;
                let is_written = ["1/ctl", "1/regs", "1/fpregs", "1/mem"].contains(&path);
                let has_right = match mode {
                    OEXEC => is_dir,
                    ORCLOSE => !path.starts_with("1/note") || path == "1/noteid",
                    _ => is_written,
                };
                let err = if has_right { ERR_BADARG } else { ERR_PERM };
                assert_eq!(open(path, mode).err(), (!is_right).then_some(err), "{path} {mode}");
            }
        }
        let ns = crate::namespace::boot().expect("there is memory");
        let made = |path: &[u8]| crate::namespace::create(&ns, path, OWRITE, 0).err();
        assert_eq!(made(b"/proc/1/ctl"), None);
        assert_eq!(made(b"/proc/1/new"), Some(ERR_PERM));
        assert_eq!(made(b"/proc/2/ctl"), Some(ERR_GONE));
    }

    /// `broken` has the number of processes that are kept after a fault, and one that is kept says
    /// so in its files.
    #[test]
    fn a_kept_process_shows_in_its_files() {
        let (_guard, _maker) = setup();
        let written = |bytes: &[u8]| dev::write(&*open("broken", OWRITE)?, 0, bytes);
        assert_eq!(contents("broken"), Ok("0\n".into()));
        assert_eq!((written(b" 8\n"), contents("broken")), (Ok(3), Ok("8\n".into())));
        for wrong in ["9", "-1", " ", "x", "1 2"] {
            assert_eq!(written(wrong.as_bytes()), Err(ERR_BADARG));
        }
        assert_eq!(contents("broken"), Ok("8\n".into()));
        let pid = proc::tests::broken::keep_one();
        assert_eq!(contents(&format!("{pid}/ctl")), Ok(format!("{pid} broken fault: test\n")));
        assert_eq!(contents(&format!("{pid}/status")).expect("it reads")[56..67], *"Broken     ");
        assert_eq!(contents(&format!("{pid}/fd")), Ok(String::new()));
        assert_eq!((written(b"0"), contents(&format!("{pid}/ctl"))), (Ok(1), Err(ERR_GONE)));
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
