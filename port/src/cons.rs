//! The console device `#c`: the files `cons`, `null` and `zero`.  `cons`
//! is the cooked line discipline over the console input queue: input is
//! echoed as it is typed, backspace erases, `^U` kills the line, `^D` at
//! the start of a line is the end of the file, and a read returns one
//! line at a time, sleeping until one arrives, while a write prints.
//! `null` reads the end of the file and discards writes; `zero` reads
//! zeros and discards writes.
//!
//! The console also serves its own root directory, the one `#c` attaches
//! to and the boot name-space binds onto `/dev`: the directory's stat is
//! named with the last component of the Chan's name and carries the
//! directory bits, and a read of it lists the three files.
//!
//! A write prints the valid UTF-8 prefix of its bytes and returns the
//! prefix's length: bytes that are not valid UTF-8 are not printed, and
//! the writer is told how many of its bytes went out.  The bytes go out
//! [`WRITE_CHUNK`] at a time, so interrupts are not masked for the length of a
//! long write, and a qlock held across the whole write keeps another
//! process's write out of the middle of it.  The kernel's own prints do not
//! take the qlock, since they come from interrupt handlers too, so one can
//! land between two chunks.
//!
//! The discipline holds one line in one global buffer, and a qlock
//! serialises readers: the read path holds the qlock for the length of
//! one read, so one reader at a time cooks and takes lines, and a second
//! reader waits for it instead of mixing its lines into the first's or
//! panicking on the input queue's single sleeper.  A line longer than
//! [`LINE_LEN`] bytes keeps its first [`LINE_LEN`] bytes.

use alloc::sync::Arc;

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_NOENT, ERR_UNSUPPORTED};
use crate::devcons;
use crate::mcslock::IrqLock;
use crate::qlock::QLock;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The console device: the files of `#c`.
pub struct Console;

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

/// The most children the console's root directory holds.
pub const CHILDREN_MAX: usize = 3;

/// The console's files, by the qid the device gives them and their
/// names: the one list the walk, the stat and the directory read share.
const CONSOLE_CHILDREN: [(Qid, &str); CHILDREN_MAX] = [
    (Qid { path: CONS_PATH, version: 0, ty: 0 }, "cons"),
    (Qid { path: NULL_PATH, version: 0, ty: 0 }, "null"),
    (Qid { path: ZERO_PATH, version: 0, ty: 0 }, "zero"),
];

/// The most bytes a cooked line holds, not counting its terminator.
pub const LINE_LEN: usize = 256;

/// The most bytes of a write that go out in one hold of the console lock,
/// which masks interrupts.  At 115200 baud this many take 1.4 ms, or twice that
/// when every one is a newline, and a PL011's receive FIFO, which interrupts
/// when it is an eighth full, has room for another 2.4 ms of input.
const WRITE_CHUNK: usize = 16;

/// The bytes the discipline acts on: backspace erases, `^U` kills the
/// line, `^D` ends the file at the start of a line, and a newline ends
/// the line.
const ERASE: u8 = 0x7f;
const KILL: u8 = 0x15;
const EOF: u8 = 0x04;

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

    /// The files have no length to cut, so `OTRUNC`, which a create of a file
    /// that exists asks for, does nothing to them.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if chan.qid().is_dir() {
            dev::open_directory(mode)?;
        } else if !matches!(mode & !OTRUNC, OREAD | OWRITE | ORDWR) {
            return Err(ERR_BADARG);
        }
        Ok(chan)
    }

    fn close(&self, _chan: &Chan) -> crate::Result<()> {
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            return dev::read_records(dev::CONSOLE, offset, buf, &CONSOLE_CHILDREN);
        }
        match chan.qid().path {
            CONS_PATH => cons_read(buf),
            NULL_PATH => Ok(0),
            ZERO_PATH => {
                buf.fill(0);
                Ok(buf.len())
            }
            _ => Err(ERR_NOENT),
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
            _ => Err(ERR_NOENT),
        }
    }
}

/// One byte from the console input, cooked into the line the discipline
/// holds.
fn cook(b: u8) {
    match b {
        b'\n' | b'\r' => {
            let full = LINE.with(|line| {
                if line.len == 0 {
                    return false;
                }
                if line.len < LINE_LEN {
                    line.buf[line.len] = b'\n';
                    line.len += 1;
                }
                true
            });
            if full {
                echo(b'\n');
            }
        }
        ERASE => {
            let erased = LINE.with(|line| {
                if line.len > 0 {
                    line.len -= 1;
                    true
                } else {
                    false
                }
            });
            if erased {
                echo(b'\x08');
                echo(b' ');
                echo(b'\x08');
            }
        }
        KILL => {
            LINE.with(|line| line.len = 0);
        }
        EOF => {
            LINE.with(|line| {
                if line.len == 0 {
                    line.eof = true;
                }
            });
        }
        b => {
            LINE.with(|line| {
                if line.len < LINE_LEN {
                    line.buf[line.len] = b;
                    line.len += 1;
                }
            });
            echo(b);
        }
    }
}

/// Echo one byte of input back to the console.
fn echo(b: u8) {
    devcons::print(format_args!("{}", b as char));
}

/// Read into `buf` from the console: the line the discipline holds, once
/// a newline ends it — or the discipline holds as much as a line takes,
/// since a longer line keeps only its first [`LINE_LEN`] bytes — cooking
/// bytes from the input queue and sleeping until one arrives; zero when
/// `^D` ended the file at the start of a line.  The read holds the
/// qlock [`READERS`] for its whole length, so one reader at a time cooks
/// and takes lines and a second reader waits for it instead of panicking
/// on the input queue's single sleeper.  A read that is interrupted, while it waits
/// for its turn, for input, or before it takes a line that is there, takes nothing:
/// the line, or what was typed of it, stays for the next.
fn cons_read(buf: &mut [u8]) -> crate::Result<usize> {
    READERS.with_interruptible(|_| {
        loop {
            crate::proc::check_interrupted()?;
            let complete = LINE.with(|line| {
                line.len > 0 && (line.buf[line.len - 1] == b'\n' || line.len == LINE_LEN)
            });
            if complete {
                let n = LINE.with(|line| {
                    let n = line.len.min(buf.len());
                    buf[..n].copy_from_slice(&line.buf[..n]);
                    line.buf.copy_within(n..line.len, 0);
                    line.len -= n;
                    n
                });
                return Ok(n);
            }
            if LINE.with(|line| core::mem::replace(&mut line.eof, false)) {
                return Ok(0);
            }
            cook(devcons::getb()?);
        }
    })
}

/// The line the discipline holds: its bytes, how many it holds, and the
/// end of the file `^D` set at the start of a line.
struct Line {
    buf: [u8; LINE_LEN],
    len: usize,
    eof: bool,
}

static LINE: IrqLock<Line> = IrqLock::new("line", Line { buf: [0; LINE_LEN], len: 0, eof: false });

/// The qlock that serialises console readers, held for the length of one
/// read: a reader cooks and takes lines under it, and a second reader
/// waits on it instead of mixing its lines into the first's or panicking
/// on the input queue's single sleeper.
static READERS: QLock<()> = QLock::new(());

/// The qlock that serialises console writers, held for the length of one
/// write.
static WRITERS: QLock<()> = QLock::new(());

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::chan::QTDIR;

    /// A reset of the held line, for the tests that cook into it.
    pub(crate) fn reset() {
        LINE.with(|line| {
            line.buf = [0; LINE_LEN];
            line.len = 0;
            line.eof = false;
        });
    }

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

    /// The bytes of the line the discipline holds.
    fn held() -> Vec<u8> {
        LINE.with(|line| line.buf[..line.len].to_vec())
    }

    /// Typed bytes collect into the line, and a newline ends it with the
    /// newline in it.
    #[test]
    fn typed_bytes_form_a_line() {
        let _lock = crate::proc::lock_for_test();
        reset();
        for b in b"ping" {
            cook(*b);
        }
        assert_eq!(held(), b"ping");
        cook(b'\n');
        assert_eq!(held(), b"ping\n");
    }

    /// Backspace erases the last byte, and at the start of a line it
    /// erases nothing.
    #[test]
    fn backspace_erases() {
        let _lock = crate::proc::lock_for_test();
        reset();
        for b in b"pg" {
            cook(*b);
        }
        cook(ERASE);
        cook(b'i');
        assert_eq!(held(), b"pi");
        cook(ERASE);
        assert_eq!(held(), b"p");
        cook(ERASE);
        assert_eq!(held(), b"");
        cook(ERASE);
        assert_eq!(held(), b"");
    }

    /// `^U` kills the whole line.
    #[test]
    fn kill_clears_the_line() {
        let _lock = crate::proc::lock_for_test();
        reset();
        for b in b"ping" {
            cook(*b);
        }
        cook(KILL);
        assert_eq!(held(), b"");
        cook(b'\n');
        assert_eq!(held(), b"");
    }

    /// `^D` at the start of a line is the end of the file, and on a line
    /// with bytes it leaves the line standing, without its newline.
    #[test]
    fn eof_and_flush() {
        let _lock = crate::proc::lock_for_test();
        reset();
        cook(EOF);
        assert!(LINE.with(|line| line.eof));

        reset();
        for b in b"ping" {
            cook(*b);
        }
        cook(EOF);
        assert!(!LINE.with(|line| line.eof));
        assert_eq!(held(), b"ping");
    }

    /// An empty line delivers nothing, and a line over the limit keeps
    /// its first bytes.
    #[test]
    fn empty_and_overlong_lines() {
        let _lock = crate::proc::lock_for_test();
        reset();
        cook(b'\n');
        assert_eq!(held(), b"");

        reset();
        for _ in 0..(LINE_LEN + 10) {
            cook(b'a');
        }
        assert_eq!(held().len(), LINE_LEN);
        cook(b'\n');
        assert_eq!(held().len(), LINE_LEN);
    }

    /// The console's files answer to their names and to nothing else.
    #[test]
    fn the_console_holds_three_files() {
        let cons = Console;
        let dev = Chan::new(crate::dev::CONSOLE, Qid { path: 1, version: 0, ty: QTDIR }, b"/dev")
            .expect("there is memory");
        assert_eq!(cons.walk(&dev, b"cons").expect("cons").qid.path, CONS_PATH);
        assert_eq!(cons.walk(&dev, b"null").expect("null").qid.path, NULL_PATH);
        assert_eq!(cons.walk(&dev, b"zero").expect("zero").qid.path, ZERO_PATH);
        assert!(cons.walk(&dev, b"nope").is_err());
    }

    /// The console serves the root's `/dev` as a directory: its stat
    /// names it `dev` and carries the directory bits, and a read of it
    /// returns the stat records of `cons`, `null` and `zero` in order,
    /// a read at an offset starting past the first record returning the
    /// records after it.
    #[test]
    fn the_dev_directory_lists_the_console_files() {
        let dev = Chan::new(crate::dev::CONSOLE, Qid { path: 1, version: 0, ty: QTDIR }, b"/dev")
            .expect("there is memory");

        let mut buf = [0u8; 64];
        let n = Console.stat(&dev, &mut buf).expect("the directory stats");
        let stat = ninep::Stat::decode(&buf[..n]).expect("the record decodes");
        assert_eq!(stat.name, "dev");
        assert_eq!(stat.qid, Qid { path: 1, version: 0, ty: QTDIR });
        assert_eq!(stat.mode & ninep::DMDIR, ninep::DMDIR);

        let mut buf = [0u8; 512];
        let n = Console.read(&dev, 0, &mut buf).expect("the directory reads");
        let first = ninep::record_len(&buf).expect("a size");
        assert_eq!(ninep::Stat::decode(&buf[..first]).expect("the first record").name, "cons");
        let second = first + ninep::record_len(&buf[first..]).expect("a size");
        assert_eq!(
            ninep::Stat::decode(&buf[first..second]).expect("the second record").name,
            "null"
        );
        let third = second + ninep::record_len(&buf[second..]).expect("a size");
        assert_eq!(
            ninep::Stat::decode(&buf[second..third]).expect("the third record").name,
            "zero"
        );
        assert_eq!(third, n);

        let n = Console.read(&dev, first as u64, &mut buf).expect("the directory reads");
        assert_eq!(ninep::Stat::decode(&buf[..n]).expect("the record decodes").name, "null");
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

    /// A read of the console that is interrupted at any point fails, and what was
    /// typed of the line goes to the next read.
    #[test]
    fn an_interrupted_read_keeps_the_line() {
        let _lock = crate::proc::lock_for_test();
        reset();
        for after in 0.. {
            running_process();
            b"pi".iter().for_each(|&b| devcons::input(b));
            let kill = || {
                crate::proc::kill_for_test(1);
                assert!(!crate::proc::is_asleep(1));
            };
            let (read, cut) = crate::arch::preempt_after(after, kill, || cons_read(&mut [0; 8]));
            assert_eq!(read, Err(dev::ERR_INTERRUPTED));
            assert!(!READERS.is_held());
            running_process();
            b"ng\n".iter().for_each(|&b| devcons::input(b));
            let mut line = [0; 8];
            assert_eq!(cons_read(&mut line), Ok(5));
            assert_eq!(&line[..5], b"ping\n");
            if !cut {
                assert!(after > 5, "the read was hardly cut");
                return;
            }
        }
    }

    /// A reader killed at any point while another has its turn leaves at once, and one
    /// that is killed before it takes a line that is there, or the end of the file,
    /// leaves that for the next.
    #[test]
    fn a_killed_reader_takes_no_turn_and_no_line() {
        let _lock = crate::proc::lock_for_test();
        for after in 0.. {
            reset();
            running_process();
            let kill = || {
                crate::proc::kill_for_test(1);
                assert!(!crate::proc::is_asleep(1), "it sleeps on");
            };
            let read = || {
                READERS.with(|_| crate::arch::preempt_after(after, kill, || cons_read(&mut [0; 8])))
            };
            let (read, cut) = read();
            assert_eq!(read, Err(dev::ERR_INTERRUPTED));
            assert!(!READERS.is_held());
            for (typed, line) in [(&b"ping\n"[..], &b"ping\n"[..]), (&[EOF], b"")] {
                running_process();
                typed.iter().for_each(|&b| cook(b));
                crate::proc::kill_for_test(1);
                assert_eq!(cons_read(&mut [0; 8]), Err(dev::ERR_INTERRUPTED));
                running_process();
                let mut buf = [0; 8];
                let n = cons_read(&mut buf).expect("the line");
                assert_eq!(&buf[..n], line);
            }
            if !cut {
                assert!(after > 0);
                return;
            }
        }
    }
}
