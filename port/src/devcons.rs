//! The console: output goes to the UART [`Console::set_uart`] registers, under the
//! output lock, and is kept in an [`EarlyLog`] until there is one.  Everything the console
//! prints also goes into the kernel log [`Kmesg`], the tail of it, which `/dev/kmesg` serves,
//! so that a program can read the boot messages once they have scrolled past, as Plan 9's
//! `kmesg` does.  Input comes from two
//! sources: the UART's driver, in its interrupt handler or a process that polls, gives it
//! to [`receive`], and a keyboard's, by way of [`crate::devinput`], to [`receive_key`].
//! Both edit and echo it as one terminal's, as [`input::line`] says, whether or not
//! anybody reads.  Readers take it with [`read`].
//!
//! # Locks
//!
//! The input lock guards the lines, the mode, the note group of the interrupt key, the
//! echo that waits and whether a source owns the echo.  Processes change the mode and
//! take lines while an interrupt handler adds to them, so it masks interrupts.  The
//! output lock guards the UART, and masks them too.
//!
//! A source works in steps, and gives up each lock before it takes the next: the
//! input lock for an edit, and, once it has no input, the input lock for the next piece of echo
//! and the output lock to write it, and at the end the process table lock to send the note
//! and again to wake a reader.  So the input and output locks have no order between them.
//! No lock is taken under the input lock.  It is itself taken under the process table
//! lock, by the test of a sleeper.
//!
//! # Two sources
//!
//! Each source edits the line itself, in the order in which they take the input lock.  The echo
//! has an owner, the one source that writes it, and that wakes the reader and sends the note
//! for what both typed.  An edit puts its echo behind what waits, in the same
//! hold, so the echo is in the order of the edits.
//!
//! - No echo is left behind, and no line or note.  To edit, and to find that the echo has an
//!   owner or to become that, is one hold of the input lock.  So is to find that no echo is left
//!   and to give it up.  Whichever comes first, the owner finds the edit or the source finds that
//!   there is no owner.
//! - Nothing is read while the echo has an owner.  So a program on another CPU, or one that
//!   preempts an owner that is a process, does not print what comes of a line before the
//!   echo of that line is out.
//! - Only a new owner starts a new run of echo, and nothing of the last is left then.
//! - A run has [`ECHO_LEN`] bytes, whoever's edits they are for.  What does not fit is
//!   dropped and its edit is done all the same.  So a run ends however much the other
//!   source types, and an owner that is an interrupt handler does too.
//! - The note of an interrupt key is sent while the echo still has an owner.  So who reads a line
//!   that was typed after the key has the note already, and does not take it to be for that line.
//! - Several interrupt keys in one run are one note, also when one comes as the note is sent, so
//!   that a run ends whatever the other source types.  But if the note group changes in between,
//!   the one before has its note at once.
//! - The UART's handler takes all that its FIFO holds whether or not it is the owner, so
//!   its interrupt ends, and nothing typed waits for the other source.
//! - The reset keys are watched for as they come and before any lock, for each source by
//!   itself.  Nothing that an owner does stops them, unless it is stuck in a hold of the
//!   output lock, which the machine's reset may print under.
//! - Each source has one call at a time: the UART has one driver, and `kbdin` lets one
//!   writer in at once.  A character of the keyboard is one unit, and the UART's bytes
//!   are units, so one of the keyboard's can come between the bytes of one typed at the
//!   UART.
//!
//! The keyboard's source is a process.  When it is preempted while it owns the echo, or is
//! held up otherwise, what is typed at the UART is edited, but waits with its echo to be read and
//! for its note, until the scheduler has the owner's turn come.  An owner never
//! sleeps, and one that is killed does all this before it ends.
//!
//! An interrupt cannot come in the middle of a print on its own CPU, because the output
//! lock masks it.  On another CPU the echo spins until the print's hold of the lock is
//! over.
//!
//! After a panic one CPU has the output for good, with [`seize`], whoever held the lock.
//!
//! No wakeup is lost: input is ready before its reader is woken, both the wakeup and
//! the reader's test take the process table lock, and the reader tests in the hold that
//! puts it to sleep.  So the test sees the line, or the wakeup finds the sleeper.
//!
//! # Input as fast as the line carries it
//!
//! Output takes as long as input, and a newline goes out as two bytes, so the echo of a
//! paste cannot keep up.  Input does not wait for it: a source looks for input after
//! each byte, or each column rubbed out, that it writes, so no more than three bytes
//! come meanwhile, which every UART's FIFO has room for.  The echo that is lost is no
//! input: the lines are right.
//!
//! An owner writes [`ECHO_LEN`] bytes of echo, which take 11 ms at 115200 baud, and one
//! rubbing out more, which takes at most 133 ms, and 21 ms for a line of 80 columns.
//! What more there is to echo is dropped, so it is done once that is written and the
//! FIFO is empty.  A paste thus costs almost all of the CPU's time while
//! it lasts.  Processes run in between the calls, until the next interrupt, for as long
//! as the FIFO takes to have in it what raises that.

use crate::arch::cpu_id;
use crate::lock::IrqLock;
use crate::once::Once;
use crate::proc::note;
use crate::qlock::QLock;
use crate::sleep::Rendez;
use core::cell::SyncUnsafeCell;
use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use input::line::{Echo, Line, SOURCES, Source, is_continuation};

pub trait Uart: Sync {
    fn putb(&self, b: u8);
    fn getb(&self) -> Option<u8>;
}

/// The early log holds this many bytes.
const EARLY_LOG_SIZE: usize = 16 * 1024;

/// The kernel log holds this many bytes, the tail of what the console has printed.
const KMESG_SIZE: usize = 16 * 1024;

/// What the console has printed: the last [`KMESG_SIZE`] bytes of it.  When it is full the
/// oldest bytes drop off the front, so what a read gives is the tail of the log, as Plan 9's
/// `kmesg` keeps.  It is held under the console's output lock, and a read takes the same lock.
struct Kmesg {
    buf: [u8; KMESG_SIZE],
    len: usize,
}

impl Kmesg {
    const fn new() -> Self {
        Self { buf: [0; KMESG_SIZE], len: 0 }
    }

    /// Keep the tail of `bytes`: what does not fit drops off the front.
    fn push(&mut self, bytes: &[u8]) {
        if bytes.len() >= KMESG_SIZE {
            self.buf.copy_from_slice(&bytes[bytes.len() - KMESG_SIZE..]);
            self.len = KMESG_SIZE;
            return;
        }
        if self.len + bytes.len() > KMESG_SIZE {
            let drop = self.len + bytes.len() - KMESG_SIZE;
            self.buf.copy_within(drop.., 0);
            self.len -= drop;
        }
        self.buf[self.len..self.len + bytes.len()].copy_from_slice(bytes);
        self.len += bytes.len();
    }

    /// The bytes of the log from `offset`, up to `buf.len()`, or none when the log has no
    /// more.  A reader that reads from where it left off gets the log as it is, and what the
    /// log has slid past by then is gone, as Plan 9's `kmesg` says.
    fn read(&self, offset: u64, buf: &mut [u8]) -> usize {
        let start = usize::try_from(offset).unwrap_or(self.len).min(self.len);
        let n = buf.len().min(self.len - start);
        buf[..n].copy_from_slice(&self.buf[start..start + n]);
        n
    }
}

/// What the console holds under its output lock: what was printed before there was a UART,
/// and the kernel log of everything it has printed.
struct ConsoleData {
    early: EarlyLog,
    kmesg: Kmesg,
}

impl ConsoleData {
    const fn new() -> Self {
        Self { early: EarlyLog::new(), kmesg: Kmesg::new() }
    }
}

/// Writes to the kernel log and to where the console writes else: the UART, or the early log
/// while there is none.
struct Tee<'a, W> {
    kmesg: &'a mut Kmesg,
    rest: W,
}

impl<W: fmt::Write> fmt::Write for Tee<'_, W> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.kmesg.push(s.as_bytes());
        self.rest.write_str(s)
    }
}

/// What was printed before the console had a UART.  When it is full it keeps
/// the oldest bytes, and counts the ones it drops.
struct EarlyLog {
    buf: [u8; EARLY_LOG_SIZE],
    len: usize,
    dropped: usize,
}

impl EarlyLog {
    const fn new() -> Self {
        Self { buf: [0; EARLY_LOG_SIZE], len: 0, dropped: 0 }
    }

    fn push(&mut self, bytes: &[u8]) {
        let kept = bytes.len().min(EARLY_LOG_SIZE - self.len);
        self.buf[self.len..self.len + kept].copy_from_slice(&bytes[..kept]);
        self.len += kept;
        self.dropped += bytes.len() - kept;
    }

    /// Write the log to `uart`, and empty it.
    fn replay(&mut self, uart: &dyn Uart) {
        use fmt::Write;
        for &b in &self.buf[..self.len] {
            putb(uart, b);
        }
        if self.dropped > 0 {
            let _ = writeln!(UartWriter { uart }, "\nconsole: dropped {} bytes", self.dropped);
        }
        self.len = 0;
        self.dropped = 0;
    }
}

impl fmt::Write for EarlyLog {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push(s.as_bytes());
        Ok(())
    }
}

/// The value of [`Cons::seized_by`] while every CPU can print.
const NOBODY: usize = usize::MAX;

/// Where console output goes, to the UART or to the log until there is one, and the CPU that
/// took it for good, if one has.
struct Cons {
    /// Whoever writes to either holds this lock, but for the CPU that took the output.  It
    /// guards the early log and the kernel log.
    log: IrqLock<ConsoleData>,
    /// Outside the lock, so that CPU makes no reference to what the holder may still use.
    uart: SyncUnsafeCell<Option<&'static dyn Uart>>,
    seized_by: AtomicUsize,
}

impl Cons {
    const fn new() -> Cons {
        Cons {
            log: IrqLock::new("cons", ConsoleData::new()),
            uart: SyncUnsafeCell::new(None),
            seized_by: AtomicUsize::new(NOBODY),
        }
    }

    /// Whether this CPU has the output for good.  Only one that masks interrupts from then
    /// on does, so nothing that asks this can move away from it.
    fn is_seized_here(&self) -> bool {
        let cpu = self.seized_by.load(Ordering::Relaxed);
        cpu != NOBODY && cpu == cpu_id()
    }

    /// The UART, for a CPU that holds the lock or has the output for good.
    fn uart(&self) -> Option<&'static dyn Uart> {
        // SAFETY: this only copies it, and `set_uart` changes it with the lock held, while
        // boot runs on the only CPU.
        unsafe { *self.uart.get() }
    }

    /// Do what [`Console::set_uart`] says.
    fn set_uart(&self, uart: &'static dyn Uart) {
        self.log.with(|data| {
            data.early.replay(uart);
            // SAFETY: whoever reads it holds the lock too, or is the CPU that this runs on.
            unsafe { *self.uart.get() = Some(uart) };
        });
    }

    /// Print `args`, under the lock unless this CPU has the output for good.  That one prints
    /// whatever another may still print from before, and nothing if there is no UART, since
    /// nobody replays the log any more.
    fn print(&self, args: fmt::Arguments) {
        // XXX: Just for testing.
        use fmt::Write;
        if self.is_seized_here() {
            if let Some(uart) = self.uart() {
                let _ = UartWriter { uart }.write_fmt(args);
            }
            return;
        }
        self.log.with(|data| {
            let _ = match self.uart() {
                Some(uart) => {
                    Tee { kmesg: &mut data.kmesg, rest: UartWriter { uart } }.write_fmt(args)
                }
                None => Tee { kmesg: &mut data.kmesg, rest: &mut data.early }.write_fmt(args),
            };
        });
    }

    /// Do what [`seize`] says.
    fn seize(&'static self, wait: impl FnOnce(&mut dyn FnMut() -> bool)) {
        if self.is_seized_here() {
            return;
        }
        self.seized_by.store(cpu_id(), Ordering::Relaxed);
        self.log.close();
        wait(&mut || self.log.is_over());
    }
}

static CONS: Cons = Cons::new();

/// Have only this CPU print from now on, after a panic, whoever holds the output lock, itself
/// included.  `wait` calls what it is given until that gives true, once the holder is done, or
/// until it has waited long enough.  Whoever else prints later waits for good.
///
/// Only one CPU may call this, which masks interrupts for good before.
pub fn seize(wait: impl FnOnce(&mut dyn FnMut() -> bool)) {
    CONS.seize(wait);
}

/// Console is what should be used in almost all cases, as it ensures threadsafe
/// use of the console.
pub struct Console;

impl Console {
    /// Set the UART the console writes to, and write to it what was printed
    /// while there was none.  Only boot does this, on the only CPU.  The caller builds the UART
    /// outside the console lock and passes a plain shared reference, so a
    /// UART that fails to build can still print.
    pub fn set_uart(uart: &'static dyn Uart) {
        CONS.set_uart(uart);
    }
}

/// Writes to a UART directly, for use while the console lock is held, so
/// that a whole print takes the lock once.
struct UartWriter<'a> {
    uart: &'a dyn Uart,
}

impl fmt::Write for UartWriter<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for b in s.bytes() {
            putb(self.uart, b);
        }
        Ok(())
    }
}

/// Write `bytes` to the console in one hold of the console lock, which
/// masks interrupts until the UART has taken them all: a caller with much to
/// write calls this with a little at a time.
pub fn write_bytes(bytes: &[u8]) {
    CONS.log.with(|data| write_bytes_to(CONS.uart(), data, bytes));
}

/// What `/dev/kmesg` reads: the bytes of the kernel log from `offset`, up to `buf.len()`, or
/// none when the log has no more.  The log is the tail of what the console has printed, so
/// what a read gives can change while it reads, as Plan 9's `kmesg` says; the offset says
/// where in the log a read is, and what has slid past by then is gone.  The log grows with
/// what is read of it, for a reader that prints the log to the console has that output logged
/// too, as in Plan 9; the read runs to the end of the log and then gives none, so it ends.
pub fn kmesg_read(offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    Ok(CONS.log.with(|data| data.kmesg.read(offset, buf)))
}

/// Write `bytes` to `uart`, or to the early log if there is none.  What is written also goes
/// into the kernel log, under the lock that guards `data`.
fn write_bytes_to(uart: Option<&dyn Uart>, data: &mut ConsoleData, bytes: &[u8]) {
    data.kmesg.push(bytes);
    let Some(uart) = uart else {
        data.early.push(bytes);
        return;
    };
    for &b in bytes {
        putb(uart, b);
    }
}

pub fn print(args: fmt::Arguments) {
    CONS.print(args);
}

#[macro_export]
macro_rules! println {
    () => ($crate::print!("\n"));
    ($($arg:tt)*) => ($crate::print!("{}\n", format_args!($($arg)*)));
}

#[macro_export]
macro_rules! print {
    ($($args:tt)*) => {{
        $crate::devcons::print(format_args!($($args)*))
    }};
}

fn putb(uart: &dyn Uart, b: u8) {
    if b == b'\n' {
        uart.putb(b'\r');
    }
    uart.putb(b);
}

/// Ctrl-T, which starts the reset keys.
const CTRL_T: u8 = 0x14;

/// Watches the console input for the keys that reset the machine: Ctrl-T
/// twice, then `r`, as on Plan 9.
struct ResetKeys {
    /// How many Ctrl-T came just before, up to two.
    ctrl_t: AtomicUsize,
}

impl ResetKeys {
    const fn new() -> Self {
        Self { ctrl_t: AtomicUsize::new(0) }
    }

    /// Whether `b` completes the keys.
    fn completed_by(&self, b: u8) -> bool {
        let before = self.ctrl_t.load(Ordering::Relaxed);
        let now = if b == CTRL_T { (before + 1).min(2) } else { 0 };
        self.ctrl_t.store(now, Ordering::Relaxed);
        before == 2 && b == b'r'
    }
}

/// What resets the machine, on machines that can.
static RESET: Once<fn()> = Once::new();

/// Call `reset` when the reset keys arrive.  It can be called from an
/// interrupt handler or after a panic, so it must not sleep.
pub fn set_reset(reset: fn()) {
    let _ = RESET.set(reset);
}

/// Note a byte typed at the UART, and reset the machine if it completes the
/// reset keys.  [`receive`] does this for every byte.  After a panic, when
/// nobody reads the input, the panic handler does it alone.
pub fn watch_for_reset(b: u8) {
    watch_source_for_reset(Source::Uart, b);
}

/// Note a character of the keyboard as [`watch_for_reset`] does, for one that does not
/// go to the console.  [`receive_key`] does this for those that do.
pub(crate) fn watch_key_for_reset(key: char) {
    Typed::key(key).watch_for_reset();
}

/// Note the byte `b`, typed at `source`, as [`watch_for_reset`] says.
fn watch_source_for_reset(source: Source, b: u8) {
    static KEYS: [ResetKeys; SOURCES] = [const { ResetKeys::new() }; SOURCES];
    if KEYS[source as usize].completed_by(b)
        && let Some(reset) = RESET.get()
    {
        reset();
    }
}

/// What a source gives the console at a time: a byte of the UART's, or a character of
/// the keyboard's.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Typed {
    bytes: [u8; char::MAX_LEN_UTF8],
    len: u8,
    source: Source,
}

impl Typed {
    const fn byte(b: u8) -> Typed {
        Typed { bytes: [b, 0, 0, 0], len: 1, source: Source::Uart }
    }

    fn key(key: char) -> Typed {
        let mut bytes = [0; char::MAX_LEN_UTF8];
        let len = key.encode_utf8(&mut bytes).len() as u8;
        Typed { bytes, len, source: Source::Keyboard }
    }

    fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len.into()]
    }

    fn watch_for_reset(&self) {
        self.bytes().iter().for_each(|&b| watch_source_for_reset(self.source, b));
    }
}

/// The bytes of echo that one owner of it writes, but for a last rubbing out.
const ECHO_LEN: usize = 128;

/// The echo that one owner writes.
struct Echoes {
    /// Each takes a byte or more to write, so there is room for all there may be.
    queue: [Echo; ECHO_LEN],
    len: usize,
    /// How many of them are written.
    done: usize,
    /// The bytes all of them take to write.
    bytes: usize,
    /// The echo before of each source was dropped, and what more there is of its
    /// character is too.
    is_cut: [bool; SOURCES],
}

impl Echoes {
    const fn new() -> Echoes {
        Echoes {
            queue: [Echo::Nothing; ECHO_LEN],
            len: 0,
            done: 0,
            bytes: 0,
            is_cut: [false; SOURCES],
        }
    }

    /// Have room for the echo of another owner.
    fn start(&mut self) {
        (self.len, self.done, self.bytes) = (0, 0, 0);
    }

    /// Have `echo`, of what `source` typed, written after what there is, or drop it.  A
    /// character of several bytes is dropped whole.
    fn push(&mut self, source: Source, echo: Echo) {
        let is_cut = &mut self.is_cut[source as usize];
        let (bytes, room) = match echo {
            Echo::Nothing => return,
            Echo::Byte(b'\n') | Echo::Control(_) => (2, 1),
            Echo::Byte(b) if is_continuation(b) => (1, if *is_cut { usize::MAX } else { 1 }),
            Echo::Byte(b) => (1, if b.is_ascii() { 1 } else { char::MAX_LEN_UTF8 }),
            Echo::RubOut(columns) => (columns * RUB_OUT.len(), 1),
        };
        *is_cut = room > ECHO_LEN.saturating_sub(self.bytes);
        if !*is_cut {
            self.queue[self.len] = echo;
            self.len += 1;
            self.bytes += bytes;
        }
    }

    /// The next piece to write, which of a rubbing out is one column.
    fn pop(&mut self) -> Option<Echo> {
        let echo = self.queue[..self.len].get_mut(self.done)?;
        if let Echo::RubOut(columns @ 2..) = echo {
            *columns -= 1;
            return Some(Echo::RubOut(1));
        }
        self.done += 1;
        Some(*echo)
    }
}

/// What blanks the column before the cursor and puts the cursor there.
const RUB_OUT: &[u8] = b"\x08 \x08";

/// What was typed, and who the interrupt key is for.
struct Input {
    line: Line,
    echoes: Echoes,
    /// The note group that gets the note, or 0 for none.  No group has the number of
    /// one that is gone, so a note to that gets to nobody.
    group: usize,
    /// A source writes the echo, and nothing is to be read before it is done.  When none
    /// does, there is no echo left.
    is_owned: bool,
    /// The group that the owner is to send the note.
    interrupted: Option<usize>,
    /// The group that it has sent the note in this run, once the echo was out.
    told: Option<usize>,
}

/// What a source does next, once it has given up the input lock.
enum Step {
    /// Send this group, if there is one, the note of the interrupt key, and look for more input.
    Post { interrupts: Option<usize> },
    /// Write a piece of echo.
    Write(Echo),
    /// Tell a reader of what was typed, if there is something to read, now that its echo is out and
    /// the note of an interrupt key is sent.  Then it is over.
    Tell { is_ready: bool },
    /// Nothing: there is no more input, and the echo is not this source's to write.
    Over,
}

impl Input {
    const fn new() -> Input {
        Input {
            line: Line::new(),
            echoes: Echoes::new(),
            group: 0,
            is_owned: false,
            interrupted: None,
            told: None,
        }
    }

    /// Whether there is something to read.
    fn is_ready(&self) -> bool {
        !self.is_owned && self.line.is_ready()
    }

    /// Do the next step of a source that has just looked for input and got `own`.
    /// `is_owner` says whether that source writes the echo, and is kept up to date.
    fn step(&mut self, is_owner: &mut bool, own: Option<Typed>) -> Step {
        if let Some(typed) = own {
            if !self.is_owned {
                (*is_owner, self.is_owned) = (true, true);
                self.echoes.start();
                self.told = None;
            }
            return Step::Post { interrupts: self.edit(typed) };
        }
        if !*is_owner {
            return Step::Over;
        }
        if let Some(echo) = self.echoes.pop() {
            return Step::Write(echo);
        }
        let interrupts = self.interrupted.take();
        if interrupts.is_some() && interrupts != self.told {
            self.told = interrupts;
            return Step::Post { interrupts };
        }
        (*is_owner, self.is_owned) = (false, false);
        Step::Tell { is_ready: self.is_ready() }
    }

    /// Do to the line what `typed` does, and leave its echo to be written.  When it has the
    /// interrupt key, this gives the group that had it before in this run, if that is another.
    fn edit(&mut self, typed: Typed) -> Option<usize> {
        let mut before = None;
        for &b in typed.bytes() {
            let effect = self.line.input(typed.source, b);
            self.echoes.push(typed.source, effect.echo);
            if effect.is_interrupt {
                self.echoes.push(typed.source, Echo::Byte(b'\n'));
                let last = self.interrupted.replace(self.group);
                before = last.filter(|&last| last != self.group);
            }
        }
        before
    }
}

/// It is a leaf: every use is [`IrqLock::with_leaf`].
static INPUT: IrqLock<Input> = IrqLock::new("input", Input::new());

/// Where the reader whose turn it is waits for a line.
static READABLE: Rendez = Rendez::new();

/// The turn of a reader, held for the length of one read.
static READERS: QLock<()> = QLock::new(());

/// Do what the bytes typed at the UART do, as its driver asks, which has one call at a
/// time.  `next` takes a byte from the UART, or gives `None` when that has none, which it
/// has done when this returns, after everything else, unless the keyboard's source writes
/// the echo.  The module's documentation says in what order things are done, and how
/// long it takes.
pub fn receive(next: impl Fn() -> Option<u8>) {
    receive_from(|| next().map(Typed::byte));
}

/// Do what the character `key`, typed at a keyboard, does, as [`receive`] does for the
/// UART.  There is one call at a time, by a process.
pub(crate) fn receive_key(key: char) {
    let mut key = Some(Typed::key(key));
    receive_from(|| key.take());
}

/// Do what one source of input types.
///
/// The reset keys work whether or not anybody reads the input and in every mode, and
/// they are input too.
fn receive_from(mut next: impl FnMut() -> Option<Typed>) {
    let post = |group: Option<usize>| {
        if let Some(group) = group {
            note::post_to_group(group, &note::INTERRUPT);
        }
    };
    let mut is_owner = false;
    loop {
        let own = next();
        if let Some(typed) = &own {
            typed.watch_for_reset();
        }
        match INPUT.with_leaf(|input| input.step(&mut is_owner, own)) {
            Step::Post { interrupts } => post(interrupts),
            Step::Write(Echo::Nothing) => {}
            Step::Write(Echo::Byte(b)) => write_bytes(&[b]),
            Step::Write(Echo::Control(b)) => write_bytes(&[b'^', b + b'@']),
            Step::Write(Echo::RubOut(_)) => write_bytes(RUB_OUT),
            Step::Tell { is_ready } => {
                if is_ready {
                    READABLE.wakeup();
                }
                return;
            }
            Step::Over => return,
        }
    }
}

/// Read into `buf` what [`Line::take`] gives, sleeping until there is something: a
/// line, or bytes of the raw mode.  0 is an end of file, which one read gets.
///
/// Readers take turns, held for a whole read.  A read that is interrupted, while it
/// waits for its turn or for input or before it takes what is there, takes nothing,
/// and leaves it for the next.
pub fn read(buf: &mut [u8]) -> crate::Result<usize> {
    if buf.is_empty() {
        return Ok(0);
    }
    READERS.with_interruptible(|_| {
        loop {
            crate::proc::check_interrupted()?;
            let take = |input: &mut Input| input.is_ready().then(|| input.line.take(buf))?;
            if let Some(len) = INPUT.with_leaf(take) {
                return Ok(len);
            }
            READABLE.sleep(|| INPUT.with_leaf(|input| input.is_ready()))?;
        }
    })
}

/// Have the interrupt key send its note to the group `group`.
pub fn set_note_group(group: usize) {
    INPUT.with_leaf(|input| input.group = group);
}

/// Whether an open file holds the console raw.  It is read and changed under the input
/// lock, so that the file is counted once, whoever shares it.
#[derive(Default)]
pub struct RawHold(AtomicBool);

impl RawHold {
    /// Hold the console raw, or no more, as `is_raw` says.
    pub fn set(&self, is_raw: bool) {
        let is_ready = INPUT.with_leaf(|input| {
            if self.0.swap(is_raw, Ordering::Relaxed) == is_raw {
                false
            } else if is_raw {
                input.line.hold_raw()
            } else {
                input.line.end_raw();
                false
            }
        });
        if is_ready {
            READABLE.wakeup();
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::arch::{on_test_cpu, splhi, splx};

    /// Forget all input, the mode and the note group.
    pub(crate) fn reset() {
        INPUT.with_leaf(|input| *input = Input::new());
    }

    /// Type `keys`, which are all there before the console looks.
    pub(crate) fn type_keys(keys: &[u8]) {
        let left = std::cell::RefCell::new(keys.iter().copied());
        receive(|| left.borrow_mut().next());
    }

    /// Type the interrupt key twice, and call `look` before each piece of its echo.
    pub(crate) fn press_interrupt_key(look: impl Fn()) {
        let keys = std::cell::RefCell::new(b"line\x03\x03".iter().copied());
        receive(|| {
            if INPUT.with_leaf(|input| input.echoes.done < input.echoes.len) {
                look();
            }
            keys.borrow_mut().next()
        });
    }

    /// Whether a reader has the turn.
    pub(crate) fn is_read() -> bool {
        READERS.is_held()
    }

    /// Run `f` with the turn of a reader taken.
    pub(crate) fn with_turn<R>(f: impl FnOnce() -> R) -> R {
        READERS.with(|_| f())
    }

    struct Recorder(std::sync::Mutex<std::vec::Vec<u8>>);

    impl Uart for Recorder {
        fn putb(&self, b: u8) {
            self.0.lock().unwrap().push(b);
        }

        fn getb(&self) -> Option<u8> {
            None
        }
    }

    fn replayed(log: &mut EarlyLog) -> std::string::String {
        let uart = Recorder(std::sync::Mutex::new(std::vec::Vec::new()));
        log.replay(&uart);
        std::string::String::from_utf8(uart.0.into_inner().unwrap()).unwrap()
    }

    /// A console and where it writes to.
    type Recorded = (&'static Cons, &'static Recorder);

    /// A console of its own that writes to a [`Recorder`], for the life of the tests.
    fn recorded() -> Recorded {
        static ALL: std::sync::Mutex<std::vec::Vec<Recorded>> =
            std::sync::Mutex::new(std::vec::Vec::new());
        let uart = Recorder(std::sync::Mutex::new(std::vec::Vec::new()));
        let uart: &'static Recorder = std::boxed::Box::leak(std::boxed::Box::new(uart));
        let cons: &'static Cons = std::boxed::Box::leak(std::boxed::Box::new(Cons::new()));
        cons.set_uart(uart);
        let recorded: Recorded = (cons, uart);
        ALL.lock().unwrap().push(recorded);
        recorded
    }

    /// A CPU that panics in the middle of a print has its message out, and the output is never
    /// free again.
    #[test]
    fn a_cpu_that_panics_in_a_print_prints() {
        let status = splhi();
        let (cons, uart) = recorded();
        cons.log.with(|_| {
            let mut looks = 0;
            cons.seize(|done| looks = (0..3).take_while(|_| !done()).count());
            assert_eq!(looks, 3, "it had the lock already");
            assert!(cons.is_seized_here());
            cons.print(format_args!("panic"));
            cons.seize(|_| panic!("it waits again"));
            cons.print(format_args!("ked"));
        });
        assert_eq!(*uart.0.lock().unwrap(), b"panicked");
        assert!(cons.log.is_over());
        let (cons, _) = recorded();
        cons.seize(|done| assert!(done()));
        splx(status);
    }

    /// Have CPU 1 hold the lock of `cons` until it is told to finish, then print `other.` and
    /// be done.  This gives what tells it to, and the thread that is CPU 1.
    fn print_slowly(
        cons: &'static Cons,
    ) -> (std::sync::mpsc::Sender<()>, std::thread::JoinHandle<()>) {
        let (is_held, held) = std::sync::mpsc::channel();
        let (finish, is_to_finish) = std::sync::mpsc::channel();
        let other = std::thread::spawn(move || {
            crate::arch::set_test_cpu_id(1);
            cons.log.with(|data| {
                is_held.send(()).unwrap();
                is_to_finish.recv().unwrap();
                assert!(!cons.is_seized_here());
                write_bytes_to(cons.uart(), data, b"other.");
            });
        });
        held.recv().unwrap();
        (finish, other)
    }

    /// The print of another CPU is over before the message, when it ends in time, and the
    /// other does not have the output for its own.
    #[test]
    fn the_message_waits_for_the_print_of_another_cpu() {
        let status = splhi();
        let (cons, uart) = recorded();
        let (finish, other) = print_slowly(cons);
        cons.seize(|done| {
            assert!(!done());
            finish.send(()).unwrap();
            while !done() {
                std::thread::yield_now();
            }
        });
        cons.print(format_args!("panic"));
        assert_eq!(*uart.0.lock().unwrap(), b"other.panic");
        other.join().unwrap();
        splx(status);
    }

    /// The message does not wait for good for a CPU that is too slow, which may go on after it.
    #[test]
    fn the_message_does_not_wait_for_a_slow_cpu() {
        let status = splhi();
        let (cons, uart) = recorded();
        let (finish, other) = print_slowly(cons);
        cons.seize(|done| assert!(!done()));
        cons.print(format_args!("panic"));
        finish.send(()).unwrap();
        other.join().unwrap();
        cons.print(format_args!("ked"));
        assert_eq!(*uart.0.lock().unwrap(), b"panicother.ked");
        splx(status);
    }

    /// A UART whose line has as much to receive as it sends: a byte of `paste` comes for
    /// each that is written, and is lost when `fifo` has 8, as the mini UART's.
    struct Pasted {
        paste: std::collections::VecDeque<u8>,
        fifo: std::collections::VecDeque<u8>,
        written: usize,
        lost: usize,
    }

    impl Pasted {
        fn arrive(&mut self) {
            let Some(b) = self.paste.pop_front() else {
                return;
            };
            if self.fifo.len() == 8 {
                self.lost += 1;
            } else {
                self.fifo.push_back(b);
            }
        }
    }

    static PASTED: std::sync::Mutex<Pasted> = std::sync::Mutex::new(Pasted {
        paste: std::collections::VecDeque::new(),
        fifo: std::collections::VecDeque::new(),
        written: 0,
        lost: 0,
    });

    struct PastedUart;

    impl Uart for PastedUart {
        fn putb(&self, _b: u8) {
            let mut pasted = PASTED.lock().unwrap();
            pasted.written += 1;
            pasted.arrive();
        }

        fn getb(&self) -> Option<u8> {
            PASTED.lock().unwrap().fifo.pop_front()
        }
    }

    /// Another CPU finds nothing to read before the echo is out, though the line is whole.
    #[test]
    fn a_line_is_read_after_its_echo() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        reset();
        let is_ready = || on_test_cpu(1, || INPUT.with_leaf(|input| input.is_ready()));
        let keys = std::cell::RefCell::new(b"ab\n".iter().copied());
        let looks = std::cell::Cell::new(0);
        receive(|| {
            assert!(!is_ready());
            looks.set(looks.get() + 1);
            keys.borrow_mut().next()
        });
        assert!(looks.get() > 4, "there was no echo");
        assert!(is_ready());
        reset();
    }

    /// A paste as fast as the line carries it is all input, though its newlines take
    /// longer to echo than to come, and each call writes no more than it may.
    #[test]
    fn a_paste_does_not_wait_for_its_echo() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        reset();
        Console::set_uart(&PastedUart);
        for lines in [&b"\n"[..], b"abc\n", "é€𐍈\n".as_bytes(), b"abcdefgh\x15i\n"] {
            let paste = lines.repeat(2000 / lines.len());
            *PASTED.lock().unwrap() = Pasted {
                paste: paste.iter().copied().collect(),
                fifo: std::collections::VecDeque::new(),
                written: 0,
                lost: 0,
            };
            while !PASTED.lock().unwrap().paste.is_empty() {
                let before = {
                    let mut pasted = PASTED.lock().unwrap();
                    pasted.arrive();
                    pasted.written
                };
                receive(|| PastedUart.getb());
                let pasted = PASTED.lock().unwrap();
                assert!(pasted.fifo.is_empty());
                assert!(pasted.written - before <= ECHO_LEN + 8 * RUB_OUT.len());
                assert_eq!(pasted.lost, 0);
            }
            let mut want = paste;
            if lines.contains(&0x15) {
                want = b"i\n".repeat(2000 / lines.len());
            }
            let mut got = std::vec![0; want.len()];
            let mut len = 0;
            while let Some(n) = INPUT.with_leaf(|input| input.line.take(&mut got[len..])) {
                len += n;
                if len == want.len() {
                    break;
                }
            }
            assert_eq!(got, want);
            assert!(!INPUT.with_leaf(|input| input.line.is_ready()));
        }
        static NONE: Recorder = Recorder(std::sync::Mutex::new(std::vec::Vec::new()));
        Console::set_uart(&NONE);
    }

    /// What there is no room to echo is dropped, a character whole, and there is room
    /// again for the next call.  A rubbing out is written column by column.
    #[test]
    fn echo_that_does_not_fit_is_dropped() {
        let written = |echoes: &mut Echoes| {
            let mut written = std::vec::Vec::new();
            while let Some(echo) = echoes.pop() {
                match echo {
                    Echo::Byte(b) => written.push(b),
                    Echo::RubOut(1) => written.push(b'<'),
                    other => panic!("{other:?}"),
                }
            }
            std::string::String::from_utf8(written).expect("whole characters")
        };
        for used in ECHO_LEN - 5..=ECHO_LEN {
            let mut echoes = Echoes::new();
            (0..used).for_each(|_| echoes.push(Source::Uart, Echo::Byte(b'a')));
            "𐍈".bytes().for_each(|b| echoes.push(Source::Uart, Echo::Byte(b)));
            let shown = if used + 4 <= ECHO_LEN { "𐍈" } else { "" };
            assert_eq!(written(&mut echoes), "a".repeat(used) + shown);
            echoes.start();
            echoes.push(Source::Uart, Echo::RubOut(300));
            echoes.push(Source::Uart, Echo::Byte(b'b'));
            assert_eq!(written(&mut echoes), "<".repeat(300));
        }
    }

    /// The rest of a character whose start was dropped is not echoed in the next run
    /// either, and the character after it is, as is what the other source types.
    #[test]
    fn a_new_run_echoes_the_next_whole_character() {
        let mut echoes = Echoes::new();
        (0..ECHO_LEN).for_each(|_| echoes.push(Source::Uart, Echo::Byte(b'a')));
        echoes.push(Source::Uart, Echo::Byte(0xc3));
        assert_eq!(echoes.len, ECHO_LEN);
        echoes.start();
        echoes.push(Source::Uart, Echo::Byte(0xa9));
        assert_eq!(echoes.len, 0, "a part of the character is echoed");
        for source in [Source::Keyboard, Source::Uart] {
            "é".bytes().for_each(|b| echoes.push(source, Echo::Byte(b)));
        }
        let shown: std::vec::Vec<Echo> = std::iter::from_fn(|| echoes.pop()).collect();
        assert_eq!(shown, "éé".bytes().map(Echo::Byte).collect::<std::vec::Vec<_>>());
    }

    static RESETS: AtomicUsize = AtomicUsize::new(0);

    /// How often the reset keys have reset, once there is something to.
    pub(crate) fn resets() -> usize {
        set_reset(|| {
            RESETS.fetch_add(1, Ordering::Relaxed);
        });
        RESETS.load(Ordering::Relaxed)
    }

    /// What was typed and is ready, all of it.
    fn taken() -> std::vec::Vec<u8> {
        let mut taken = std::vec::Vec::new();
        let mut buf = [0; 64];
        while let Some(len) = INPUT.with_leaf(|input| input.line.take(&mut buf)) {
            taken.extend_from_slice(&buf[..len]);
        }
        taken
    }

    /// Whether nobody writes the echo and none is left.
    fn is_free() -> bool {
        INPUT.with_leaf(|input| !input.is_owned && input.echoes.pop().is_none())
    }

    /// Forget all input, have the echo recorded, and forget what was.
    fn record() {
        reset();
        Console::set_uart(&ECHOED);
        ECHOED.0.lock().unwrap().clear();
    }

    /// What was echoed since [`record`].
    fn echoed() -> std::string::String {
        std::string::String::from_utf8(ECHOED.0.lock().unwrap().clone()).expect("text")
    }

    static ECHOED: Recorder = Recorder(std::sync::Mutex::new(std::vec::Vec::new()));

    /// Whether `all` is `one` with the bytes of `other` whole somewhere in it.
    fn is_one_in_other(all: &[u8], one: &[u8], other: &[u8]) -> bool {
        (0..=one.len()).any(|at| *all == [&one[..at], other, &one[at..]].concat())
    }

    /// Whichever source comes at whatever step of the other's, all is one line, in an
    /// order in which it was typed, and its echo is in the same order and whole.
    #[test]
    fn a_second_source_at_any_step_is_one_line() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        Console::set_uart(&ECHOED);
        let uart = || type_keys(b"abc");
        let keyboard = || receive_key('é');
        for is_uart_first in [true, false] {
            for after in 0.. {
                reset();
                ECHOED.0.lock().unwrap().clear();
                let ((), cut) = if is_uart_first {
                    crate::arch::preempt_after(after, keyboard, uart)
                } else {
                    crate::arch::preempt_after(after, uart, keyboard)
                };
                assert!(is_free(), "{after}: something is left behind");
                type_keys(b"\n");
                let line = taken();
                let (typed, "\n") = std::str::from_utf8(&line).expect("text").split_at(5) else {
                    panic!("{after}: {line:?} is no line");
                };
                assert!(is_one_in_other(typed.as_bytes(), b"abc", "é".as_bytes()), "{typed}");
                let echoed = ECHOED.0.lock().unwrap().clone();
                assert_eq!(String::from_utf8(echoed), Ok(std::format!("{typed}\r\n")));
                if !cut {
                    assert!(after > 4, "the source was hardly cut");
                    break;
                }
            }
        }
    }

    /// What the other source types while the echo has an owner is edited at once, but is read,
    /// and its interrupt key sends the note, only when the owner has written the echo.  Neither
    /// is lost, wherever the owner is.
    #[test]
    fn a_line_and_a_note_wait_for_the_owner_of_the_echo() {
        const READER: crate::proc::Pid = 1;
        let _lock = crate::proc::lock_for_test();
        for after in 0.. {
            crate::proc::reset_for_test();
            record();
            assert_eq!(crate::proc::kproc("reader", |_| {}, 0), READER);
            let _files = crate::proc::run_for_test("noted");
            let noted = crate::proc::up().expect("it runs");
            set_note_group(note::group(noted).expect("it lives"));
            crate::proc::with_table(|table| table.procs[0].state = crate::proc::State::Running);
            crate::mach::mach().current.store(READER, Ordering::Relaxed);

            let was_owned = std::rc::Rc::new(std::cell::Cell::new(false));
            let uart = {
                let was_owned = std::rc::Rc::clone(&was_owned);
                move || {
                    was_owned.set(INPUT.with_leaf(|input| input.is_owned));
                    assert!(crate::proc::is_asleep(READER), "nobody waits for the line");
                    type_keys(b"\x03ab\n");
                    let is_owned = was_owned.get();
                    assert_eq!(crate::proc::is_asleep(READER), is_owned, "the reader");
                    assert_ne!(crate::proc::has_note_for_test(noted), is_owned, "the note");
                }
            };
            let keyboard = move || {
                crate::arch::preempt_next(after, uart);
                receive_key('x');
            };
            let mut buf = [0; 8];
            let (got, _) = crate::arch::preempt_after(usize::MAX, keyboard, || read(&mut buf));
            assert_eq!(got.map(|len| &buf[..len]), Ok(&b"ab\n"[..]));
            assert!(crate::proc::has_note_for_test(noted), "the note is lost");
            assert!(is_free());
            assert_eq!(echoed(), "x^C\r\nab\r\n");
            if !was_owned.get() {
                assert!(after > 2, "the source was hardly cut");
                break;
            }
        }
        crate::proc::reset_for_test();
        reset();
    }

    /// Nobody can read a line before the note of an interrupt key that was typed before it is sent.
    /// A shell would take the note to be for that line.
    #[test]
    fn a_note_comes_before_the_line_that_was_typed_after_its_key() {
        let _lock = crate::proc::lock_for_test();
        for after in 0.. {
            crate::proc::reset_for_test();
            record();
            let _files = crate::proc::run_for_test("noted");
            let noted = crate::proc::up().expect("it runs");
            set_note_group(note::group(noted).expect("it lives"));
            let look = move || {
                let is_ready = INPUT.with_leaf(|input| input.is_ready());
                let is_noted = crate::proc::has_note_for_test(noted);
                assert!(is_noted || !is_ready, "{after}: the line is there first");
            };
            let type_all = || type_keys(b"x\x03ab\n");
            let ((), was_cut) = crate::arch::preempt_after(after, look, type_all);
            assert_eq!(taken(), b"ab\n");
            assert!(crate::proc::has_note_for_test(noted), "the note is lost");
            if !was_cut {
                assert!(after > 4, "the source was hardly cut");
                break;
            }
        }
        crate::proc::reset_for_test();
        reset();
    }

    /// The other source's edits that fill the owner's run are all done.  As much of their
    /// echo as fits is written, in order, and the next owner has a run of its own.
    #[test]
    fn echo_with_no_room_in_the_run_is_dropped_and_the_edit_is_not() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        record();
        let typed: std::vec::Vec<u8> = (0..200).map(|i| b'a' + i % 26).collect();
        let uart = {
            let typed = typed.clone();
            move || type_keys(&typed)
        };
        crate::arch::preempt_after(0, uart, || receive_key('é'));
        assert!(is_free());
        let line = ["é".as_bytes(), &typed[..]].concat();
        assert_eq!(echoed().as_bytes(), &line[..ECHO_LEN]);
        type_keys(b"!\n");
        assert_eq!(taken(), [&line[..], b"!\n"].concat());
        assert!(echoed().ends_with("!\r\n"));
    }

    /// A run ends though the other source types an interrupt key each time that a note is sent.
    #[test]
    fn a_run_ends_however_often_it_is_interrupted() {
        let mut input = Input::new();
        input.group = 1;
        let (mut is_owner, mut is_other) = (false, false);
        input.step(&mut is_owner, Some(Typed::byte(b'\x03')));
        let mut notes = 0;
        for _ in 0..ECHO_LEN * 2 {
            input.step(&mut is_other, Some(Typed::key('\x03')));
            match input.step(&mut is_owner, None) {
                Step::Post { interrupts } => notes += usize::from(interrupts.is_some()),
                Step::Tell { .. } => {
                    assert_eq!(notes, 1);
                    return;
                }
                _ => {}
            }
        }
        panic!("the run goes on");
    }

    /// One run of echo ends though the other source types as fast as it is written, or
    /// has all that was typed rubbed out over and over.
    #[test]
    fn a_run_of_echo_ends() {
        for keys in [&b"x"[..], b"\n", b"\x01\x01\x15", b"abcdefgh\x15"] {
            let mut input = Input::new();
            let (mut is_owner, mut is_other) = (false, false);
            input.step(&mut is_owner, Some(Typed::byte(b'u')));
            let mut written = 0;
            for &b in keys.iter().cycle() {
                input.step(&mut is_other, Some(Typed::key(b.into())));
                assert!(!is_other, "there are two owners");
                written += match input.step(&mut is_owner, None) {
                    Step::Write(Echo::RubOut(_)) => RUB_OUT.len(),
                    Step::Write(Echo::Control(_) | Echo::Byte(b'\n')) => 2,
                    Step::Write(_) => 1,
                    _ => break,
                };
                assert!(written <= ECHO_LEN + 8 * RUB_OUT.len(), "it goes on");
            }
            assert!(!is_owner && !input.is_owned);
        }
    }

    /// Every call has room for its echo, whatever those before it echoed.
    #[test]
    fn each_owner_has_a_run_of_its_own() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        record();
        for _ in 0..2 * ECHO_LEN / 8 {
            type_keys(b"abcd\n");
            "efg\n".chars().for_each(receive_key);
        }
        assert_eq!(echoed(), "abcd\r\nefg\r\n".repeat(2 * ECHO_LEN / 8));
    }

    /// A paste as fast as the line carries it, while a process rubs out the longest line
    /// there is for the keyboard, is all input.
    #[test]
    fn a_paste_does_not_wait_for_the_keyboards_echo() {
        static IS_TYPING: AtomicBool = AtomicBool::new(false);
        fn interrupt() {
            receive(|| PastedUart.getb());
            if IS_TYPING.load(Ordering::Relaxed) {
                crate::arch::preempt_next(0, interrupt);
            }
        }
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        record();
        type_keys(&[1; input::line::LINE_LEN]);
        Console::set_uart(&PastedUart);
        let paste = b"abcdefg\n".repeat(400);
        *PASTED.lock().unwrap() = Pasted {
            paste: paste.iter().copied().collect(),
            fifo: std::collections::VecDeque::new(),
            written: 0,
            lost: 0,
        };
        IS_TYPING.store(true, Ordering::Relaxed);
        crate::arch::preempt_after(0, interrupt, || {
            receive_key('\x15');
            IS_TYPING.store(false, Ordering::Relaxed);
        });
        Console::set_uart(&ECHOED);
        assert!(is_free());
        let (came, lost) = {
            let pasted = PASTED.lock().unwrap();
            (paste.len() - pasted.paste.len(), pasted.lost)
        };
        assert!(came >= 2 * input::line::LINE_LEN * RUB_OUT.len());
        assert_eq!(lost, 0);
        INPUT.with_leaf(|input| input.line.hold_raw());
        assert_eq!(taken(), paste[..came]);
        reset();
    }

    /// Sets its flag when it is dropped, by a panic too, so that nobody waits for ever.
    struct SetOnDrop<'a>(&'a AtomicBool);

    impl Drop for SetOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    /// The echo of what is typed just as the owner on another CPU gives it up is written.
    #[test]
    fn no_echo_is_left_as_its_owner_gives_it_up() {
        static MAY_END: AtomicBool = AtomicBool::new(false);
        static HAS_ENDED: AtomicBool = AtomicBool::new(false);
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        record();
        MAY_END.store(false, Ordering::Relaxed);
        HAS_ENDED.store(false, Ordering::Relaxed);
        let is_owned = || INPUT.with_leaf(|input| input.is_owned);
        std::thread::scope(|scope| {
            let _let_end = SetOnDrop(&MAY_END);
            scope.spawn(|| {
                let _ended = SetOnDrop(&HAS_ENDED);
                crate::arch::set_test_cpu_id(1);
                let byte = std::cell::Cell::new(Some(b'u'));
                receive(|| {
                    let b = byte.take();
                    while b.is_none() && !MAY_END.load(Ordering::Acquire) {
                        std::thread::yield_now();
                    }
                    b
                });
            });
            let wait_while_owned = move |owned: bool| {
                while is_owned() == owned && !HAS_ENDED.load(Ordering::Acquire) {
                    std::thread::yield_now();
                }
            };
            wait_while_owned(false);
            let give_up = move || {
                MAY_END.store(true, Ordering::Release);
                wait_while_owned(true);
            };
            crate::arch::preempt_after(0, give_up, || receive_key('k'));
        });
        assert!(is_free());
        assert_eq!(echoed(), "uk");
        type_keys(b"\n");
        assert_eq!(taken(), b"uk\n");
    }

    /// A line completed at the keyboard at any point of a read wakes the reader.
    #[test]
    fn the_keyboard_wakes_a_reader() {
        let _lock = crate::proc::lock_for_test();
        for after in 0.. {
            crate::proc::reset_for_test();
            reset();
            let pid = crate::proc::kproc("reader", |_| {}, 0);
            crate::proc::with_table(|table| table.procs[0].state = crate::proc::State::Running);
            crate::mach::mach().current.store(pid, Ordering::Relaxed);
            let press = || {
                receive_key('é');
                receive_key('\n');
                assert!(!crate::proc::is_asleep(1), "it sleeps on");
            };
            let mut buf = [0; 8];
            let (got, cut) = crate::arch::preempt_after(after, press, || read(&mut buf));
            assert_eq!(got.map(|len| &buf[..len]), Ok("é\n".as_bytes()));
            if !cut {
                assert!(after > 3, "the read was hardly cut");
                break;
            }
        }
        crate::proc::reset_for_test();
    }

    /// Two CPUs that type at once leave nothing behind, and each one's keep their order.
    #[test]
    fn two_cpus_type_at_once() {
        const COUNT: usize = if cfg!(miri) { 60 } else { 1024 };
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        reset();
        let hold = RawHold::default();
        hold.set(true);
        let start = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                crate::arch::set_test_cpu_id(1);
                start.wait();
                (0..COUNT).for_each(|i| receive_key(char::from(b'a' + (i % 26) as u8)));
            });
            start.wait();
            for i in 0..COUNT {
                type_keys(&[b'A' + (i % 26) as u8]);
            }
        });
        assert!(is_free());
        let (upper, lower): (std::vec::Vec<u8>, std::vec::Vec<u8>) =
            taken().iter().partition(|b| b.is_ascii_uppercase());
        for (typed, first) in [(upper, b'A'), (lower, b'a')] {
            assert_eq!(typed.len(), COUNT);
            assert!(typed.iter().zip(0..).all(|(&b, i)| b == first + (i % 26) as u8));
        }
        hold.set(false);
    }

    /// The reset keys count for the source they are typed at, and work while the owner of
    /// the echo gets no further.
    #[test]
    fn the_reset_keys_are_each_sources_own() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        reset();
        let before = resets();
        type_keys(b"\x14\x14");
        receive_key('r');
        receive_key('\x14');
        type_keys(b"x");
        receive_key('\x14');
        assert_eq!(resets(), before);
        type_keys(b"\x14\x14");
        receive_key('r');
        assert_eq!(resets(), before + 1);
        type_keys(b"r");
        assert_eq!(resets(), before + 2);

        let uart = move || {
            type_keys(b"\x14\x14r");
            assert!(INPUT.with_leaf(|input| input.is_owned), "nobody owns the echo");
            assert_eq!(resets(), before + 3);
        };
        crate::arch::preempt_after(0, uart, || receive_key('x'));
        reset();
    }

    /// A character of the UART's that there is no room for is dropped whole, line and
    /// echo, though the keyboard types in the middle of it.
    #[test]
    fn a_refused_character_is_dropped_whole() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        record();
        type_keys(&[b'a'; 253]);
        ECHOED.0.lock().unwrap().clear();
        type_keys(b"\xf0");
        receive_key('x');
        type_keys(b"\x90\x8d\x88\n");
        assert_eq!(taken(), [&[b'a'; 253][..], b"x\n"].concat());
        assert_eq!(echoed(), "x\r\n");

        let mut echoes = Echoes::new();
        (0..ECHO_LEN - 3).for_each(|_| echoes.push(Source::Uart, Echo::Byte(b'a')));
        echoes.push(Source::Uart, Echo::Byte(0xf0));
        echoes.push(Source::Keyboard, Echo::Byte(b'x'));
        [0x90, 0x8d, 0x88].iter().for_each(|&b| echoes.push(Source::Uart, Echo::Byte(b)));
        assert_eq!(echoes.len, ECHO_LEN - 2, "a part of the character is echoed");
    }

    /// A newline that a terminal sends with its return is part of that, though the
    /// keyboard types in between, and the keyboard's own is not.
    #[test]
    fn a_return_and_the_other_sources_newline_are_two() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        reset();
        type_keys(b"\r\n");
        assert_eq!(taken(), b"\n");
        type_keys(b"\r");
        receive_key('\n');
        assert_eq!(taken(), b"\n\n", "the keyboard's is not the UART's");
        type_keys(b"\n");
        assert_eq!(taken(), b"", "the UART's own is part of its return");
    }

    /// The reset keys reset in both modes.  They are input too.
    #[test]
    fn the_reset_keys_reset_in_every_mode() {
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        reset();
        resets();
        let before = RESETS.load(Ordering::Relaxed);
        type_keys(b"\x14\x14");
        assert_eq!(RESETS.load(Ordering::Relaxed), before);
        type_keys(b"r\n");
        assert_eq!(RESETS.load(Ordering::Relaxed), before + 1);
        let hold = RawHold::default();
        hold.set(true);
        type_keys(b"\x14\x14r");
        assert_eq!(RESETS.load(Ordering::Relaxed), before + 2);
        hold.set(false);
        let mut buf = [0; 8];
        for want in [&b"\x14\x14r\n"[..], b"\x14\x14r"] {
            let len = INPUT.with_leaf(|input| input.line.take(&mut buf)).expect("input");
            assert_eq!(buf[..len], *want);
        }
    }

    #[test]
    fn early_log_is_replayed_once_in_order() {
        let mut log = EarlyLog::new();
        log.push(b"one\n");
        log.push(b"two\n");
        assert_eq!(replayed(&mut log), "one\r\ntwo\r\n");
        assert_eq!(replayed(&mut log), "");
    }

    #[test]
    fn full_early_log_keeps_the_oldest_and_counts_the_rest() {
        let mut log = EarlyLog::new();
        log.push(b"first");
        log.push(&[b'x'; EARLY_LOG_SIZE]);
        log.push(b"last");
        let text = replayed(&mut log);
        assert!(text.starts_with("firstxxx"));
        assert!(text.ends_with("x\r\nconsole: dropped 9 bytes\r\n"));
    }

    /// The kernel log keeps the tail of what is printed: what does not fit drops off the
    /// front, and a read gives the log from where it is told to read, and none at the end.
    #[test]
    fn kmesg_keeps_the_tail() {
        let mut log = Kmesg::new();
        log.push(b"first");
        log.push(&[b'x'; KMESG_SIZE - 2]);
        log.push(b"tail");
        let mut buf = [0; KMESG_SIZE + 4];
        assert_eq!(log.read(0, &mut buf), KMESG_SIZE);
        assert!(buf[..KMESG_SIZE - 4].iter().all(|&b| b == b'x'));
        assert!(buf[..KMESG_SIZE].ends_with(b"tail"));
        assert_eq!(log.read((KMESG_SIZE - 4) as u64, &mut buf), 4);
        assert_eq!(&buf[..4], b"tail");
        assert_eq!(log.read(KMESG_SIZE as u64, &mut buf), 0);
    }

    /// What is printed in one piece that is bigger than the whole log keeps its tail.
    #[test]
    fn a_push_bigger_than_the_log_keeps_its_tail() {
        let mut log = Kmesg::new();
        log.push(b"before");
        log.push(&[b'x'; KMESG_SIZE + 10]);
        let mut buf = [0; KMESG_SIZE];
        assert_eq!(log.read(0, &mut buf), KMESG_SIZE);
        assert!(buf.iter().all(|&b| b == b'x'));
        assert_eq!(log.read(KMESG_SIZE as u64, &mut buf), 0);
    }

    /// What the console prints goes into the kernel log, whether it prints before the UART is
    /// there or after, and once only: what the early log replays is already in it.
    #[test]
    fn the_kernel_log_keeps_what_the_console_prints() {
        let cons: &'static Cons = std::boxed::Box::leak(std::boxed::Box::new(Cons::new()));
        cons.print(format_args!("early"));
        let uart = Recorder(std::sync::Mutex::new(std::vec::Vec::new()));
        let uart: &'static Recorder = std::boxed::Box::leak(std::boxed::Box::new(uart));
        cons.set_uart(uart);
        cons.print(format_args!("late"));
        let mut buf = [0; 64];
        let n = cons.log.with(|data| data.kmesg.read(0, &mut buf));
        assert_eq!(std::str::from_utf8(&buf[..n]).unwrap(), "earlylate");
        assert_eq!(*uart.0.lock().unwrap(), b"earlylate");
    }

    /// What is written to the console in pieces goes into the kernel log too, once only.
    #[test]
    fn write_bytes_goes_into_the_kernel_log() {
        let uart = Recorder(std::sync::Mutex::new(std::vec::Vec::new()));
        let mut data = ConsoleData::new();
        write_bytes_to(None, &mut data, b"one");
        write_bytes_to(Some(&uart), &mut data, b"two");
        let mut buf = [0; 64];
        assert_eq!(data.kmesg.read(0, &mut buf), 6);
        assert_eq!(&buf[..6], b"onetwo");
        assert_eq!(*uart.0.lock().unwrap(), b"two");
    }

    #[test]
    fn reset_keys_are_two_ctrl_t_and_r() {
        let completes = |keys: &[u8]| {
            let reset_keys = ResetKeys::new();
            keys.iter().filter(|b| reset_keys.completed_by(**b)).count()
        };
        assert_eq!(completes(b"\x14\x14r"), 1);
        assert_eq!(completes(b"ping\n\x14\x14\x14r"), 1);
        assert_eq!(completes(b"\x14\x14r\x14\x14r"), 2);
        for other in [&b"r"[..], b"\x14r", b"\x14x\x14r", b"\x14\x14xr", b"\x14\x14R", b"\x14\x14"]
        {
            assert_eq!(completes(other), 0, "{other:?}");
        }
        assert_eq!(completes(b"\x14\x14rr"), 1);
    }
}
