//! The console: output goes to the UART [`Console::set_uart`] registers, under the
//! output lock, and is kept in an [`EarlyLog`] until there is one.  Input comes from a
//! driver's interrupt handler, or from a process that polls, with [`receive`], which
//! edits and echoes it as [`crate::line`] says, whether or not anybody reads.  Readers
//! take it with [`read`].
//!
//! # Locks
//!
//! The input lock guards the lines, the mode, the echo that waits and the note group of
//! the interrupt key.  Processes change the mode and take lines while an interrupt
//! handler adds to them, so it masks interrupts.  The output lock guards the UART, and
//! masks them too.
//!
//! [`receive`] works in steps, and gives up each lock before it takes the next: the
//! input lock for an edit, the process table lock to wake a reader and again to send the
//! note, and, once no input waits, the input lock for the next piece of echo and the
//! output lock to write it.  So the input and output locks have no order between them.
//! No lock is taken under the input lock.  It is itself taken under the process table
//! lock, by the test of a sleeper.
//!
//! There is one caller of [`receive`] at a time, a driver's, and that alone keeps the
//! echo in the order of the edits.  An interrupt cannot come in the middle of a print on
//! its own CPU, because the output lock masks it.  On another CPU the echo spins until
//! the print's hold of the lock is over.  A reader there, or one that preempts the
//! process that polls, can print before the echo of the line it read.
//!
//! No wakeup is lost: a line is ready before its reader is woken, both the wakeup and
//! the reader's test take the process table lock, and the reader tests in the hold that
//! puts it to sleep.  So the test sees the line, or the wakeup finds the sleeper.
//!
//! # Input as fast as the line carries it
//!
//! Output takes as long as input, and a newline goes out as two bytes, so the echo of a
//! paste cannot keep up.  Input does not wait for it: [`receive`] looks for input after
//! each byte, or each column rubbed out, that it writes, so no more than three bytes
//! come meanwhile, which every UART's FIFO has room for.  The echo that is lost is no
//! input: the lines are right.
//!
//! One call writes [`ECHO_LEN`] bytes of echo, which take 11 ms at 115200 baud, and one
//! rubbing out more, which takes at most 133 ms, and 21 ms for a line of 80 columns.
//! What more there is to echo is dropped, so the call ends once that is written and the
//! FIFO is empty.  A paste thus costs almost all of the CPU's time while it lasts.
//! Processes run in between the calls, until the next interrupt, for as long as the FIFO
//! takes to have in it what raises that.

use crate::line::{Echo, Line, is_continuation};
use crate::mcslock::IrqLock;
use crate::once::Once;
use crate::proc::note;
use crate::qlock::QLock;
use crate::sleep::Rendez;
use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

pub trait Uart: Sync {
    fn putb(&self, b: u8);
    fn getb(&self) -> Option<u8>;
}

/// The early log holds this many bytes.
const EARLY_LOG_SIZE: usize = 16 * 1024;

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

/// Where console output goes: to the UART, or to the log until there is one.
struct Output {
    uart: Option<&'static dyn Uart>,
    log: EarlyLog,
}

static CONS: IrqLock<Output> = IrqLock::new("cons", Output { uart: None, log: EarlyLog::new() });

/// Console is what should be used in almost all cases, as it ensures threadsafe
/// use of the console.
pub struct Console;

impl Console {
    /// Set the UART the console writes to, and write to it what was printed
    /// while there was none.  The caller builds the UART
    /// outside the console lock and passes a plain shared reference, so a
    /// UART that fails to build can still print.
    pub fn set_uart(uart: &'static dyn Uart) {
        CONS.with(|cons| {
            cons.log.replay(uart);
            cons.uart = Some(uart);
        });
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
    CONS.with(|cons| {
        let Some(uart) = cons.uart else {
            cons.log.push(bytes);
            return;
        };
        for &b in bytes {
            putb(uart, b);
        }
    });
}

pub fn print(args: fmt::Arguments) {
    // XXX: Just for testing.
    use fmt::Write;
    CONS.with(|cons| {
        let _ = match cons.uart {
            Some(uart) => UartWriter { uart }.write_fmt(args),
            None => cons.log.write_fmt(args),
        };
    });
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

static RESET_KEYS: ResetKeys = ResetKeys::new();

/// What resets the machine, on machines that can.
static RESET: Once<fn()> = Once::new();

/// Call `reset` when the reset keys arrive.  It can be called from an
/// interrupt handler or after a panic, so it must not sleep.
pub fn set_reset(reset: fn()) {
    let _ = RESET.set(reset);
}

/// Note a byte of console input, and reset the machine if it completes the
/// reset keys.  [`receive`] does this for every byte.  After a panic, when
/// nobody reads the input, the panic handler does it alone.
pub fn watch_for_reset(b: u8) {
    if RESET_KEYS.completed_by(b)
        && let Some(reset) = RESET.get()
    {
        reset();
    }
}

/// The bytes of echo that one call of [`receive`] writes, but for a last rubbing out.
const ECHO_LEN: usize = 128;

/// The echo of one call of [`receive`].
struct Echoes {
    /// Each takes a byte or more to write, so there is room for all there may be.
    queue: [Echo; ECHO_LEN],
    len: usize,
    /// How many of them are written.
    done: usize,
    /// The bytes all of them take to write.
    bytes: usize,
    /// The echo before was dropped, and what more there is of its character is too.
    is_cut: bool,
}

impl Echoes {
    const fn new() -> Echoes {
        Echoes { queue: [Echo::Nothing; ECHO_LEN], len: 0, done: 0, bytes: 0, is_cut: false }
    }

    /// Have room for the echo of another call.
    fn start(&mut self) {
        (self.len, self.done, self.bytes) = (0, 0, 0);
    }

    /// Have `echo` written after what there is, or drop it.  A character of several
    /// bytes is dropped whole.
    fn push(&mut self, echo: Echo) {
        let (bytes, room) = match echo {
            Echo::Nothing => return,
            Echo::Byte(b'\n') | Echo::Control(_) => (2, 1),
            Echo::Byte(b) if is_continuation(b) => (1, if self.is_cut { usize::MAX } else { 1 }),
            Echo::Byte(b) => (1, if b.is_ascii() { 1 } else { char::MAX_LEN_UTF8 }),
            Echo::RubOut(columns) => (columns * RUB_OUT.len(), 1),
        };
        self.is_cut = room > ECHO_LEN.saturating_sub(self.bytes);
        if !self.is_cut {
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
}

impl Input {
    const fn new() -> Input {
        Input { line: Line::new(), echoes: Echoes::new(), group: 0 }
    }
}

/// It is a leaf: every use is [`IrqLock::with_leaf`].
static INPUT: IrqLock<Input> = IrqLock::new("input", Input::new());

/// Where the reader whose turn it is waits for a line.
static READABLE: Rendez = Rendez::new();

/// The turn of a reader, held for the length of one read.
static READERS: QLock<()> = QLock::new(());

/// Do what the bytes typed at the console do, as a driver's interrupt handler asks.
/// `next` takes a byte from the UART, or gives `None` when that has none, which it has
/// done after everything else when this returns.  The module's documentation says in
/// what order things are done, and how long it takes.
pub fn receive(next: impl Fn() -> Option<u8>) {
    INPUT.with_leaf(|input| input.echoes.start());
    loop {
        while let Some(b) = next() {
            input(b);
        }
        match INPUT.with_leaf(|input| input.echoes.pop()) {
            None => return,
            Some(Echo::Nothing) => {}
            Some(Echo::Byte(b)) => write_bytes(&[b]),
            Some(Echo::Control(b)) => write_bytes(&[b'^', b + b'@']),
            Some(Echo::RubOut(_)) => write_bytes(RUB_OUT),
        }
    }
}

/// Do what the byte `b` does, and leave its echo to be written.
///
/// The reset keys work whether or not anybody reads the input and in every mode, and
/// they are input too.
fn input(b: u8) {
    watch_for_reset(b);
    let (effect, group) = INPUT.with_leaf(|input| {
        let effect = input.line.input(b);
        input.echoes.push(effect.echo);
        if effect.is_interrupt {
            input.echoes.push(Echo::Byte(b'\n'));
        }
        (effect, input.group)
    });
    if effect.is_ready {
        READABLE.wakeup();
    }
    if effect.is_interrupt {
        note::post_to_group(group, &note::INTERRUPT);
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
            if let Some(len) = INPUT.with_leaf(|input| input.line.take(buf)) {
                return Ok(len);
            }
            READABLE.sleep(|| INPUT.with_leaf(|input| input.line.is_ready()))?;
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

    /// Forget all input, the mode and the note group.
    pub(crate) fn reset() {
        INPUT.with_leaf(|input| *input = Input::new());
    }

    /// Type `keys`, which are all there before the console looks.
    pub(crate) fn type_keys(keys: &[u8]) {
        let left = std::cell::RefCell::new(keys.iter().copied());
        receive(|| left.borrow_mut().next());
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
            (0..used).for_each(|_| echoes.push(Echo::Byte(b'a')));
            "𐍈".bytes().for_each(|b| echoes.push(Echo::Byte(b)));
            let shown = if used + 4 <= ECHO_LEN { "𐍈" } else { "" };
            assert_eq!(written(&mut echoes), "a".repeat(used) + shown);
            echoes.start();
            echoes.push(Echo::RubOut(300));
            echoes.push(Echo::Byte(b'b'));
            assert_eq!(written(&mut echoes), "<".repeat(300));
        }
    }

    /// The reset keys reset in both modes.  They are input too.
    #[test]
    fn the_reset_keys_reset_in_every_mode() {
        static RESETS: AtomicUsize = AtomicUsize::new(0);
        let _lock = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        reset();
        set_reset(|| {
            RESETS.fetch_add(1, Ordering::Relaxed);
        });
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
