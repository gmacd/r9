//! The console: output goes to the UART [`Console::set_uart`] registers, under the
//! output lock, and is kept in an [`EarlyLog`] until there is one.  Input comes from a
//! driver's interrupt handler, or from a process that polls, a byte at a time, with
//! [`input`], which edits and echoes it as [`crate::line`] says, whether or not anybody
//! reads.  Readers take it with [`read`].
//!
//! # Locks
//!
//! The input lock guards the lines, the mode and the note group of the interrupt key.
//! Processes change the mode and take lines while an interrupt handler adds to them, so
//! it masks interrupts.  The output lock guards the UART, and masks them too.
//!
//! [`input`] does its work in steps, and gives up each lock before it takes the next:
//! the input lock for the edit, the output lock for the echo, and the process table lock
//! to wake a reader and again to send the note.  So the input and output locks have no
//! order between them.  The only nesting is that a sleeper tests for input with the
//! input lock under the process table lock, which is why nothing is woken or noted under
//! the input lock.
//!
//! There is one caller of [`input`] at a time, a driver's, and that alone keeps the echo
//! in the order of the edits.  An interrupt cannot come in the middle of a print on its
//! own CPU, because the output lock masks it.  On another CPU the echo spins until the
//! print's hold of the lock is over.
//!
//! No wakeup is lost: a line is ready before its reader is woken, both the wakeup and
//! the reader's test take the process table lock, and the reader tests in the hold that
//! puts it to sleep.  So the test sees the line, or the wakeup finds the sleeper.
//!
//! The echo of a line that is rubbed out can take tens of milliseconds at 115200 baud,
//! in the interrupt handler.  What is typed meanwhile is lost once the UART's FIFO is
//! full.

use crate::line::{Echo, Line};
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
/// reset keys.  [`input`] does this for every byte.  After a panic, when
/// nobody reads the input, the panic handler does it alone.
pub fn watch_for_reset(b: u8) {
    if RESET_KEYS.completed_by(b)
        && let Some(reset) = RESET.get()
    {
        reset();
    }
}

/// What was typed, and who the interrupt key is for.
struct Input {
    line: Line,
    /// The note group that gets the note, or 0 for none.  No group has the number of
    /// one that is gone, so a note to that gets to nobody.
    group: usize,
}

static INPUT: IrqLock<Input> = IrqLock::new("input", Input { line: Line::new(), group: 0 });

/// Where the reader whose turn it is waits for a line.
static READABLE: Rendez = Rendez::new();

/// The turn of a reader, held for the length of one read.
static READERS: QLock<()> = QLock::new(());

/// Do what the byte `b`, typed at the console, does, as a driver's interrupt handler
/// asks.  The module's documentation says in what order.
///
/// The reset keys work whether or not anybody reads the input and in every mode, and
/// they are input too.
pub fn input(b: u8) {
    watch_for_reset(b);
    let (effect, group) = INPUT.with(|input| (input.line.input(b), input.group));
    match effect.echo {
        Echo::Nothing => {}
        Echo::Byte(b) => write_bytes(&[b]),
        Echo::Control(b) => write_bytes(&[b'^', b + b'@']),
        Echo::RubOut(columns) => (0..columns).for_each(|_| write_bytes(b"\x08 \x08")),
    }
    if effect.is_ready {
        READABLE.wakeup();
    }
    if effect.is_interrupt {
        write_bytes(b"\n");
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
            if let Some(len) = INPUT.with(|input| input.line.take(buf)) {
                return Ok(len);
            }
            READABLE.sleep(|| INPUT.with(|input| input.line.is_ready()))?;
        }
    })
}

/// Have the interrupt key send its note to the group `group`.
pub fn set_note_group(group: usize) {
    INPUT.with(|input| input.group = group);
}

/// Whether an open file holds the console raw.  It is read and changed under the input
/// lock, so that the file is counted once, whoever shares it.
#[derive(Default)]
pub struct RawHold(AtomicBool);

impl RawHold {
    /// Hold the console raw, or no more, as `is_raw` says.
    pub fn set(&self, is_raw: bool) {
        let is_ready = INPUT.with(|input| {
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
        INPUT.with(|input| *input = Input { line: Line::new(), group: 0 });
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
