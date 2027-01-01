//! The console device `#c`, after Plan 9's `cons(3)`.  It also serves its own root
//! directory, the one `#c` attaches to and the boot name space binds onto `/dev`.
//!
//! - `cons`: a read gives a line typed at the terminal, sleeping until there is one, as
//!   [`crate::devcons`] says, and a write prints.
//! - `consctl`, which is only written: `rawon` puts the console in raw mode, in which a
//!   read of `cons` gives bytes as they are typed, until `rawoff` is written to the same
//!   open file or that is closed.  The mode lasts while any open file asks for it.
//!   `notegroup`, r9's own, has the interrupt key send its note to the note group the
//!   writer is in then, and `notegroup N` to the one the process N is in then.  A process
//!   that has ended is refused with [`ERR_GONE`](proc::ERR_GONE), and a kernel process,
//!   which is in no group, and one that the writer may not send a note to, with [`ERR_PERM`]; the key stays with the group that had it.
//! - `pid` and `ppid`: the pid of the process that reads, and of its parent, or 0 when
//!   that has gone.  It is a decimal number and nothing after it.
//! - `time`: the seconds and the nanoseconds since the epoch, the ticks of the monotonic
//!   clock and how many of them a second has.  They are decimal, the first right-aligned
//!   in 11 columns and the others in 21, each with a blank after it.  A decimal number
//!   written to it sets the seconds, which only the host's owner may.  Until then the machine's clock,
//!   if [`set_time`] was given one, says what the time is, and else it is since boot.
//! - `user`: the user that the process belongs to that reads.  A write has the writer belong to
//!   the user it names, as [`proc::become_user`] says.
//! - `hostowner`: the host's owner.  A write names another, as [`proc::set_host_owner`] says.
//! - `kmesg`: the kernel log, the tail of what the console has printed: the last 16 kilobytes
//!   of it, so that a program can read the boot messages once they have scrolled past, as
//!   Plan 9's `kmesg` does.  A read gives the log from where its offset is, and what has slid
//!   past by then is gone, as [`devcons::kmesg_read`] says.
//! - `null` reads as the end of the file, and `zero` as zeros, and both take any write.
//!
//! A write to `cons` prints the valid UTF-8 prefix of its bytes and returns the
//! prefix's length: bytes that are not valid UTF-8 are not printed, and
//! the writer is told how many of its bytes went out.  The bytes go out
//! [`WRITE_CHUNK`] at a time, so interrupts are not masked for the length of a
//! long write, and a qlock held across the whole write keeps another
//! process's write out of the middle of it.  The kernel's own prints and the echo do
//! not take the qlock, since they come from interrupt handlers too, so one can
//! land between two chunks.

use core::sync::atomic::{AtomicU64, Ordering};

use alloc::sync::Arc;

use crate::chan::{Chan, Node, Private, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_NOENT, ERR_NOMEM, ERR_UNSUPPORTED, Owner, Text};
use crate::devcons::{self, RawHold};
use crate::proc::{self, Pid, User};
use crate::qlock::QLock;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The console device: the files of `#c`.
pub struct Console;

/// The error string for a message `consctl` does not know.
pub const ERR_BADCTL: &str = "bad console control message";

/// The qid of the console's root directory: the directory `#c` attaches
/// to and the boot name-space binds onto `/dev`.  Its path number is the
/// `cons` file's, and the directory bit tells it from the file, which the
/// stat, the read and the open branch on before they match by path.
pub fn root_qid() -> Qid {
    Qid { path: CONS_PATH, version: 0, ty: QTDIR }
}

/// The path number of the console's `cons` file.
pub const CONS_PATH: u64 = 1;

/// The path number of the console's `null` file.
pub const NULL_PATH: u64 = 2;

/// The path number of the console's `zero` file.
pub const ZERO_PATH: u64 = 3;

/// The path numbers of the other files.
const CONSCTL_PATH: u64 = 4;
const PID_PATH: u64 = 5;
const PPID_PATH: u64 = 6;
const TIME_PATH: u64 = 7;
const USER_PATH: u64 = 8;
const HOSTOWNER_PATH: u64 = 9;
const KMESG_PATH: u64 = 10;

/// The console's files, by the qid the device gives them and their
/// names: the one list the walk, the stat and the directory read share.
const CONSOLE_CHILDREN: [(Qid, &str); 10] = [
    file(CONS_PATH, "cons"),
    file(NULL_PATH, "null"),
    file(ZERO_PATH, "zero"),
    file(CONSCTL_PATH, "consctl"),
    file(PID_PATH, "pid"),
    file(PPID_PATH, "ppid"),
    file(TIME_PATH, "time"),
    file(USER_PATH, "user"),
    file(HOSTOWNER_PATH, "hostowner"),
    file(KMESG_PATH, "kmesg"),
];

const fn file(path: u64, name: &str) -> (Qid, &str) {
    (Qid { path, version: 0, ty: 0 }, name)
}

/// The most bytes of a write that go out in one hold of the console lock,
/// which masks interrupts.  At 115200 baud this many take 1.4 ms, or twice that
/// when every one is a newline, and a PL011's receive FIFO, which interrupts
/// when it is an eighth full, has room for another 2.4 ms of input.
const WRITE_CHUNK: usize = 16;

/// The nanoseconds in a second.
const SECOND: u64 = 1_000_000_000;

/// The time since the epoch when the monotonic clock was 0, in nanoseconds.
static EPOCH: AtomicU64 = AtomicU64::new(0);

/// Set the time to `seconds` since the epoch.  Its nanoseconds must fit in an `i64`.
pub fn set_time(seconds: u64) -> crate::Result<()> {
    let now = seconds.checked_mul(SECOND).filter(|&now| now <= i64::MAX as u64);
    let epoch = now.ok_or(ERR_BADARG)?.wrapping_sub(crate::arch::monotonic_ns());
    EPOCH.store(epoch, Ordering::Relaxed);
    Ok(())
}

/// What `time` reads as.
fn time() -> Text<78> {
    let ticks = crate::arch::monotonic_ns();
    let now = EPOCH.load(Ordering::Relaxed).wrapping_add(ticks);
    Text::format(format_args!("{:>11} {now:>21} {ticks:>21} {SECOND:>21} ", now / SECOND))
}

/// The number `text` is, in decimal digits and nothing else.
fn decimal(text: &[u8]) -> crate::Result<u64> {
    let digits = text.iter().all(u8::is_ascii_digit).then_some(text);
    let number = digits.and_then(|text| core::str::from_utf8(text).ok()?.parse().ok());
    number.ok_or(ERR_BADARG)
}

/// The process that uses the device.
fn caller() -> crate::Result<proc::Info> {
    proc::info(proc::up().ok_or(ERR_UNSUPPORTED)?)
}

/// Do what the message in `buf`, written to the `consctl` that `chan` is, says.
fn control(chan: &Chan, buf: &[u8]) -> crate::Result<()> {
    let Private::Console(hold) = chan.private() else {
        return Err(ERR_UNSUPPORTED);
    };
    match buf.trim_ascii() {
        b"rawon" => hold.set(true),
        b"rawoff" => hold.set(false),
        b"notegroup" => set_note_group_of(caller()?.pid)?,
        message => {
            let pid = message.strip_prefix(b"notegroup ").ok_or(ERR_BADCTL)?;
            set_note_group_of(decimal(pid.trim_ascii_start())? as Pid)?;
        }
    }
    Ok(())
}

/// Have the interrupt key send its note to the group that the process `pid` is in.
fn set_note_group_of(pid: Pid) -> crate::Result<()> {
    devcons::set_note_group(proc::group_to_interrupt(pid)?);
    Ok(())
}

/// `n` as text.
fn number(n: usize) -> Text<20> {
    Text::format(format_args!("{n}"))
}

impl Dev for Console {
    /// The console has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(dev::ERR_BADSPEC) }
    }

    fn walk(&self, _dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        CONSOLE_CHILDREN
            .iter()
            .find(|(_, name)| name.as_bytes() == elem)
            .map(|(qid, _)| (*qid).into())
            .ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let qid = chan.qid();
        let name = if qid.is_dir() {
            core::str::from_utf8(crate::devroot::last_component(chan.name()))
                .map_err(|_| ERR_NOENT)?
        } else {
            CONSOLE_CHILDREN
                .iter()
                .find(|(child, _)| child.path == qid.path)
                .map(|(_, name)| *name)
                .ok_or(ERR_NOENT)?
        };
        dev::record_of(dev::CONSOLE, qid, name).encode(buf)
    }

    fn owner(&self, _qid: Qid) -> Owner {
        Owner::Host
    }

    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        if qid.is_dir() {
            return Ok(0o555);
        }
        Ok(match qid.path {
            CONSCTL_PATH => 0o222,
            PID_PATH | PPID_PATH | KMESG_PATH => 0o444,
            TIME_PATH | HOSTOWNER_PATH => 0o644,
            _ => 0o666,
        })
    }

    /// The files have no length to cut, so `OTRUNC`, which a create of a file
    /// that exists asks for, does nothing to them.  A file that only gives is opened to
    /// read, and `consctl` to write.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if chan.qid().is_dir() {
            dev::open_directory(mode)?;
            return Ok(chan);
        }
        let is_right = match chan.qid().path {
            CONSCTL_PATH => mode & !OTRUNC == OWRITE,
            PID_PATH | PPID_PATH | KMESG_PATH => mode == OREAD,
            _ => matches!(mode & !OTRUNC, OREAD | OWRITE | ORDWR),
        };
        if !is_right {
            return Err(ERR_BADARG);
        }
        if chan.qid().path == CONSCTL_PATH {
            let hold = Arc::try_new(RawHold::default()).map_err(|_| ERR_NOMEM)?;
            chan.set_private(Private::Console(hold));
        }
        Ok(chan)
    }

    /// An open `consctl` that goes, as with the last process that has it, no longer
    /// holds the console raw.
    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if let Private::Console(hold) = chan.private() {
            hold.set(false);
        }
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            return dev::read_records(dev::CONSOLE, offset, buf, &CONSOLE_CHILDREN);
        }
        match chan.qid().path {
            CONS_PATH => devcons::read(buf),
            NULL_PATH => Ok(0),
            ZERO_PATH => {
                buf.fill(0);
                Ok(buf.len())
            }
            PID_PATH => Ok(number(caller()?.pid).read_at(offset, buf)),
            PPID_PATH => Ok(number(caller()?.parent).read_at(offset, buf)),
            TIME_PATH => Ok(time().read_at(offset, buf)),
            USER_PATH => Ok(dev::read_at(caller()?.user.as_str().as_bytes(), offset, buf)),
            HOSTOWNER_PATH => Ok(dev::read_at(proc::host_owner().as_str().as_bytes(), offset, buf)),
            KMESG_PATH => devcons::kmesg_read(offset, buf),
            _ => Err(ERR_UNSUPPORTED),
        }
    }

    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            return Err(ERR_UNSUPPORTED);
        }
        match chan.qid().path {
            CONS_PATH => {
                let text = match core::str::from_utf8(buf) {
                    Ok(text) => text,
                    Err(e) => core::str::from_utf8(&buf[..e.valid_up_to()]).unwrap_or(""),
                };
                WRITERS
                    .with(|_| text.as_bytes().chunks(WRITE_CHUNK).for_each(devcons::write_bytes));
                Ok(text.len())
            }
            NULL_PATH | ZERO_PATH => Ok(buf.len()),
            CONSCTL_PATH => control(chan, buf).map(|()| buf.len()),
            TIME_PATH => set_time(decimal(buf.trim_ascii())?).map(|()| buf.len()),
            USER_PATH => {
                User::new(buf.trim_ascii()).and_then(proc::become_user).map(|()| buf.len())
            }
            HOSTOWNER_PATH => {
                User::new(buf.trim_ascii()).and_then(proc::set_host_owner).map(|()| buf.len())
            }
            _ => Err(ERR_UNSUPPORTED),
        }
    }
}

/// The qlock that serialises console writers, held for the length of one
/// write.
static WRITERS: QLock<()> = QLock::new(());

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::devcons::tests::type_keys;

    /// A UART that records the bytes written to it.
    struct Recorder(std::sync::Mutex<Vec<u8>>);

    static RECORDER: Recorder = Recorder(std::sync::Mutex::new(Vec::new()));

    impl devcons::Uart for Recorder {
        fn putb(&self, b: u8) {
            self.0.lock().expect("the recorder").push(b);
        }

        fn getb(&self) -> Option<u8> {
            None
        }
    }

    /// Put the table back to its boot state and make a running process in it,
    /// which a write needs to take the writers' qlock.
    fn running_process() {
        crate::proc::reset_for_test();
        let pid = crate::proc::kproc("writer", |_| {}, 0);
        crate::proc::with_table(|table| table.procs[0].state = crate::proc::State::Running);
        crate::mach::mach().current.store(pid, core::sync::atomic::Ordering::Relaxed);
    }

    /// A Chan for the file `path`, opened with `mode`.
    fn open(path: u64, mode: u64) -> crate::Result<Arc<Chan>> {
        let chan = Chan::new(dev::CONSOLE, Qid { path, version: 0, ty: 0 }, b"file");
        dev::open(chan.expect("there is memory"), mode)
    }

    /// The root is a directory with the name it was reached by, which lists every file
    /// there is a walk to.
    #[test]
    fn the_root_lists_the_files() {
        let dev = Chan::new(dev::CONSOLE, root_qid(), b"/dev").expect("there is memory");
        let mut buf = [0; 64];
        let len = Console.stat(&dev, &mut buf).expect("the directory stats");
        let stat = ninep::Stat::decode(&buf[..len]).expect("the record decodes");
        assert_eq!((stat.name, stat.qid), ("dev", root_qid()));
        assert_eq!(stat.mode & ninep::DMDIR, ninep::DMDIR);

        let mut buf = [0; 1024];
        let len = Console.read(&dev, 0, &mut buf).expect("the directory reads");
        let mut at = 0;
        for name in
            ["cons", "null", "zero", "consctl", "pid", "ppid", "time", "user", "hostowner", "kmesg"]
        {
            let end = at + ninep::record_len(&buf[at..len]).expect("a size");
            let stat = ninep::Stat::decode(&buf[at..end]).expect("the record decodes");
            assert_eq!(stat.name, name);
            assert_eq!(Console.walk(&dev, name.as_bytes()).expect("it is there").qid, stat.qid);
            at = end;
        }
        assert_eq!(at, len);
        assert!(Console.walk(&dev, b"nope").is_err());
    }

    /// Each file opens only for what it does.
    #[test]
    fn a_file_opens_for_what_it_does() {
        let _lock = crate::proc::lock_for_test();
        for (path, right) in [
            (CONS_PATH, &[OREAD, OWRITE, ORDWR, OWRITE | OTRUNC][..]),
            (TIME_PATH, &[OREAD, OWRITE, ORDWR, OWRITE | OTRUNC]),
            (USER_PATH, &[OREAD, OWRITE, ORDWR, OWRITE | OTRUNC]),
            (HOSTOWNER_PATH, &[OREAD, OWRITE, ORDWR, OWRITE | OTRUNC]),
            (CONSCTL_PATH, &[OWRITE, OWRITE | OTRUNC]),
            (PID_PATH, &[OREAD]),
            (PPID_PATH, &[OREAD]),
            (KMESG_PATH, &[OREAD]),
        ] {
            for mode in [OREAD, OWRITE, ORDWR, OWRITE | OTRUNC, OREAD | OTRUNC, 3] {
                let is_right = right.contains(&mode) || (right.len() == 4 && mode == OTRUNC);
                assert_eq!(open(path, mode).is_ok(), is_right, "{path} {mode}");
            }
        }
    }

    /// `kmesg` gives the tail of what the console has printed: what was written to the
    /// console just before is there, and the read ends where the log ends.
    #[test]
    fn kmesg_gives_the_tail_of_what_was_printed() {
        let _lock = crate::proc::lock_for_test();
        let file = open(KMESG_PATH, OREAD).expect("it opens");
        crate::devcons::write_bytes(b"kmesg-test-marker");
        let mut buf = [0; 1024];
        let len = dev::read(&file, 0, &mut buf).expect("it reads");
        let text = String::from_utf8(buf[..len].to_vec()).expect("text");
        assert!(text.contains("kmesg-test-marker"));
        assert_eq!(dev::read(&file, u64::MAX, &mut buf), Ok(0));
    }

    /// The time has the fields and widths of Plan 9's, a write sets the seconds, and it
    /// goes on from there.
    #[test]
    fn the_time_is_set_and_goes_on() {
        let _lock = crate::proc::lock_for_test();
        let file = open(TIME_PATH, ORDWR).expect("it opens");
        let read = |offset| {
            let mut buf = [0; 100];
            let len = dev::read(&file, offset, &mut buf).expect("it reads");
            String::from_utf8(buf[..len].to_vec()).expect("text")
        };
        crate::arch::set_test_monotonic_ns(5 * SECOND);
        assert_eq!(dev::write(&file, 0, b" 1700000000\n"), Ok(12));
        crate::arch::set_test_monotonic_ns(6 * SECOND + 7);
        let want = " 1700000001   1700000001000000007            6000000007            1000000000 ";
        assert_eq!(read(0), want);
        assert_eq!(read(70), want[70..]);
        assert_eq!(read(78), "");
        assert_eq!(dev::write(&file, 0, b"0"), Ok(1));
        assert_eq!(read(0)[..34], *"          0                     0 ");
        assert_eq!(dev::write(&file, 0, b"9223372036"), Ok(10));
        assert_eq!(read(0)[..34], *" 9223372036   9223372036000000000 ");
        for bad in [&b""[..], b" ", b"-1", b"+1", b"1x", b"1 2", b"9223372037", &[b'9'; 30]] {
            assert_eq!(dev::write(&file, 0, bad), Err(ERR_BADARG));
        }
        EPOCH.store(0, Ordering::Relaxed);
        crate::arch::set_test_monotonic_ns(0);
    }

    /// The files of users say who asks and who owns the host, and a write names another.
    #[test]
    fn the_files_of_users_read_and_write() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        drop(crate::proc::run_for_test("a"));
        let [user, owner] =
            [USER_PATH, HOSTOWNER_PATH].map(|path| open(path, ORDWR).expect("it opens"));
        let read = |file: &Arc<Chan>| {
            let mut buf = [0; 40];
            let len = dev::read(file, 0, &mut buf).expect("it reads");
            String::from_utf8(buf[..len].to_vec()).expect("text")
        };
        assert_eq!((read(&user), read(&owner)), ("r9".into(), "r9".into()));
        assert_eq!(dev::write(&owner, 0, b"a b"), Err(proc::ERR_BADUSER));
        assert_eq!(dev::write(&owner, 0, b" eve\n"), Ok(5));
        assert_eq!((read(&user), read(&owner)), ("eve".into(), "eve".into()));
        assert_eq!(dev::write(&user, 0, b"none"), Ok(4));
        assert_eq!((read(&user), read(&owner)), ("none".into(), "eve".into()));
        for file in [&user, &owner] {
            assert_eq!(dev::write(file, 0, b"eve"), Err(dev::ERR_PERM));
        }
        crate::proc::reset_for_test();
    }

    /// What a read gets that must not sleep.
    fn line() -> Vec<u8> {
        let mut buf = [0; 100];
        let len = devcons::read(&mut buf).expect("a line");
        buf[..len].to_vec()
    }

    /// The console is raw while an open `consctl` asks for it: each counts once, however
    /// often it asks, and no more once it is closed.
    #[test]
    fn the_console_is_raw_while_a_file_asks() {
        let _lock = crate::proc::lock_for_test();
        devcons::tests::reset();
        running_process();
        let is_raw = || {
            type_keys(b"x\x08\n");
            match &line()[..] {
                b"\n" => false,
                b"x\x08\n" => true,
                other => panic!("{other:?}"),
            }
        };
        let [a, b] = [(); 2].map(|_| open(CONSCTL_PATH, OWRITE).expect("it opens"));
        let write = |file: &Arc<Chan>, text: &[u8]| dev::write(file, 0, text);
        assert!(!is_raw());
        assert_eq!(write(&a, b"rawoff"), Ok(6));
        assert_eq!(write(&a, b"rawon\n"), Ok(6));
        assert_eq!(write(&a, b"rawon"), Ok(5));
        assert!(is_raw());
        assert_eq!(write(&b, b"rawon"), Ok(5));
        assert_eq!(write(&a, b"rawoff"), Ok(6));
        assert_eq!(write(&a, b"rawoff"), Ok(6));
        assert!(is_raw());
        let shared = Arc::clone(&b);
        drop(b);
        assert!(is_raw());
        drop(shared);
        assert!(!is_raw());
        assert_eq!(write(&a, b"rawon"), Ok(5));
        drop(a);
        assert!(!is_raw());

        let c = open(CONSCTL_PATH, OWRITE).expect("it opens");
        for bad in [&b""[..], b"raw", b"holdon", b"rawon rawoff", b"notegroups"] {
            assert_eq!(write(&c, bad), Err(ERR_BADCTL));
        }
        for bad in [&b"notegroup x"[..], b"notegroup -1", b"notegroup 1 2"] {
            assert_eq!(write(&c, bad), Err(ERR_BADARG));
        }
        crate::proc::reset_for_test();
    }

    /// The echo is written as it is typed, with nobody reading, a rubbed out column at a
    /// time.
    #[test]
    fn keys_are_echoed_as_they_are_typed() {
        let _lock = crate::proc::lock_for_test();
        devcons::tests::reset();
        crate::proc::reset_for_test();
        devcons::Console::set_uart(&RECORDER);
        let before = RECORDER.0.lock().expect("the recorder").len();
        type_keys("pé\x08i\x01\x15\rab\x03".as_bytes());
        let written = RECORDER.0.lock().expect("the recorder")[before..].to_vec();
        let rubbed = "\x08 \x08".repeat(4);
        let want = std::format!("pé\x08 \x08i^A{rubbed}\r\nab^C\r\n");
        assert_eq!(String::from_utf8(written).as_deref(), Ok(&*want));
    }

    /// A read of the console that is interrupted at any point fails, and what was
    /// typed goes to the next read.
    #[test]
    fn an_interrupted_read_keeps_the_line() {
        let _lock = crate::proc::lock_for_test();
        devcons::tests::reset();
        for after in 0.. {
            running_process();
            type_keys(b"pi");
            let kill = || {
                crate::proc::kill_for_test(1);
                assert!(!crate::proc::is_asleep(1));
            };
            let read = || devcons::read(&mut [0; 8]);
            let (read, cut) = crate::arch::preempt_after(after, kill, read);
            assert_eq!(read, Err(dev::ERR_INTERRUPTED));
            assert!(!devcons::tests::is_read());
            running_process();
            type_keys(b"ng\n");
            assert_eq!(line(), b"ping\n");
            if !cut {
                assert!(after > 3, "the read was hardly cut");
                return;
            }
        }
    }

    /// A line that is completed at any point of a read, before the test for one, between
    /// that and the sleep, or in the sleep, is what the read gets.  So is a pending line
    /// that raw mode makes ready.
    #[test]
    fn a_line_is_not_missed() {
        let _lock = crate::proc::lock_for_test();
        devcons::tests::reset();
        for keys in [&b"ping\n"[..], b"\x04"] {
            for after in 0.. {
                running_process();
                let finish = move || {
                    type_keys(keys);
                    assert!(!crate::proc::is_asleep(1), "it sleeps on");
                };
                let (got, cut) = crate::arch::preempt_after(after, finish, line);
                assert_eq!(got, keys.strip_suffix(b"\x04").unwrap_or(keys));
                if !cut {
                    assert!(after > 3, "the read was hardly cut");
                    break;
                }
            }
        }
        for after in 0.. {
            running_process();
            type_keys(b"pi");
            let go_raw = || {
                RawHold::default().set(true);
                assert!(!crate::proc::is_asleep(1), "it sleeps on");
            };
            let (got, cut) = crate::arch::preempt_after(after, go_raw, line);
            assert_eq!(got, b"pi");
            devcons::tests::reset();
            if !cut {
                break;
            }
        }
        crate::proc::reset_for_test();
    }

    /// A line that the interrupt key drops after it woke a reader, at any point of the read, is
    /// not read, and the reader waits for the next.
    #[test]
    fn a_line_before_the_interrupt_key_is_not_read() {
        let _lock = crate::proc::lock_for_test();
        devcons::tests::reset();
        for after in 0.. {
            running_process();
            let interrupt = || {
                type_keys(b"old\nold\n\x04");
                devcons::receive_key('\x03');
                type_keys(b"new\n");
            };
            let (got, cut) = crate::arch::preempt_after(after, interrupt, line);
            assert_eq!(got, b"new\n");
            if !cut {
                assert!(after > 3, "the read was hardly cut");
                break;
            }
        }
        crate::proc::reset_for_test();
    }

    /// A reader killed at any point while another has its turn leaves at once, and one
    /// that is killed before it takes a line that is there, or the end of the file,
    /// leaves that for the next.
    #[test]
    fn a_killed_reader_takes_no_turn_and_no_line() {
        let _lock = crate::proc::lock_for_test();
        for after in 0.. {
            devcons::tests::reset();
            running_process();
            let kill = || {
                crate::proc::kill_for_test(1);
                assert!(!crate::proc::is_asleep(1), "it sleeps on");
            };
            let read = || devcons::read(&mut [0; 8]);
            let (read, cut) =
                devcons::tests::with_turn(|| crate::arch::preempt_after(after, kill, read));
            assert_eq!(read, Err(dev::ERR_INTERRUPTED));
            assert!(!devcons::tests::is_read());
            for (typed, want) in [(&b"ping\n"[..], &b"ping\n"[..]), (&[0x04], b"")] {
                running_process();
                type_keys(typed);
                crate::proc::kill_for_test(1);
                assert_eq!(devcons::read(&mut [0; 8]), Err(dev::ERR_INTERRUPTED));
                running_process();
                assert_eq!(line(), want);
            }
            if !cut {
                assert!(after > 0);
                return;
            }
        }
    }

    /// `null` reads the end of the file and takes writes, and `zero`
    /// reads zeros and takes writes.
    #[test]
    fn null_and_zero() {
        let chan_null =
            Chan::new(crate::dev::CONSOLE, Qid { path: NULL_PATH, version: 0, ty: 0 }, b"null")
                .expect("there is memory");
        let chan_zero =
            Chan::new(crate::dev::CONSOLE, Qid { path: ZERO_PATH, version: 0, ty: 0 }, b"zero")
                .expect("there is memory");
        let mut buf = [0xff; 8];
        assert_eq!(Console.read(&chan_null, 0, &mut buf), Ok(0));
        assert_eq!(Console.write(&chan_null, 0, b"x"), Ok(1));
        assert_eq!(Console.read(&chan_zero, 0, &mut buf), Ok(8));
        assert!(buf.iter().all(|&b| b == 0));
        assert_eq!(Console.write(&chan_zero, 0, b"x"), Ok(1));
    }

    /// A write of `cons` returns the length of the bytes it prints: its
    /// whole length when they are valid UTF-8, and the length of the
    /// valid prefix when they are not, so the writer is told how many of
    /// its bytes went out.
    #[test]
    fn write_returns_the_length_of_the_bytes_it_prints() {
        let _lock = crate::proc::lock_for_test();
        running_process();
        let chan_cons =
            Chan::new(crate::dev::CONSOLE, Qid { path: CONS_PATH, version: 0, ty: 0 }, b"cons")
                .expect("there is memory");
        assert_eq!(Console.write(&chan_cons, 0, b"ok"), Ok(2));
        assert_eq!(Console.write(&chan_cons, 0, b"a\xffb"), Ok(1));
        assert_eq!(Console.write(&chan_cons, 0, b"\xff"), Ok(0));
        assert_eq!(Console.write(&chan_cons, 0, b"a\xe2\x82"), Ok(1));
        assert_eq!(Console.write(&chan_cons, 0, b""), Ok(0));
        crate::proc::reset_for_test();
    }

    /// A write longer than a chunk goes out whole and in order, a newline
    /// with a carriage return before it.  The recorder first gets what other
    /// tests printed while there was no UART.
    #[test]
    fn a_long_write_goes_out_in_chunks() {
        let _lock = crate::proc::lock_for_test();
        running_process();
        let chan =
            Chan::new(crate::dev::CONSOLE, Qid { path: CONS_PATH, version: 0, ty: 0 }, b"cons")
                .expect("there is memory");
        let mut text = [b'a'; 3 * WRITE_CHUNK + 1];
        text[WRITE_CHUNK] = b'\n';
        text[3 * WRITE_CHUNK] = b'z';

        devcons::Console::set_uart(&RECORDER);
        let before = RECORDER.0.lock().expect("the recorder").len();
        assert_eq!(Console.write(&chan, 0, &text), Ok(text.len()));

        let written = RECORDER.0.lock().expect("the recorder")[before..].to_vec();
        let mut want = text.to_vec();
        want.insert(WRITE_CHUNK, b'\r');
        assert_eq!(written, want);
        crate::proc::reset_for_test();
    }
}
