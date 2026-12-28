//! The console: output goes to the UART [`Console::set_uart`] registers,
//! under the console lock, and is kept in an [`EarlyLog`] until there is one;
//! input is a ring buffer that drivers fill from
//! their interrupt handlers, or from a process that polls, with [`input`],
//! and readers take the oldest byte with [`getb`], which sleeps on a
//! [`Rendez`] until one arrives, or with [`try_getb`], which does not.
//! [`input`] wakes the sleeper after it puts the byte in, so a reader never
//! misses a byte.

use crate::mcslock::IrqLock;
use crate::once::Once;
use crate::sleep::Rendez;
use core::cell::UnsafeCell;
use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};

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

/// The input ring holds this many bytes.  A reader that echoes what it reads
/// sends more than it takes in, so it falls behind a paste, and the ring holds
/// what is still to be read.
const INPUT_SIZE: usize = 4096;

/// Console input: bytes a driver's interrupt handler puts in, and the
/// oldest a reader takes out.  One producer and one consumer, so the ring
/// is lock-free: `buf` is written only by the producer and read only by
/// the consumer, each handover ordered by a release store to the index the
/// other side acquires.
struct Input {
    buf: UnsafeCell<[u8; INPUT_SIZE]>,
    /// Bytes put in, ever.  Written only by the producer.
    head: AtomicUsize,
    /// Bytes taken out, ever.  Written only by the consumer.
    tail: AtomicUsize,
}

// SAFETY: the producer writes a slot only when the count of unread bytes is
// below the ring's size, which the consumer's acquire load of `tail` shows
// means the consumer has finished with that slot, and publishes the byte
// with a release store to `head`.  The consumer reads a slot only after its
// acquire load of `head` sees the producer's release store, and frees the
// slot with a release store to `tail`.  So no two cores touch a slot at the
// same time, and every read sees the byte that was written to it.
unsafe impl Sync for Input {}

impl Input {
    const fn new() -> Self {
        Self {
            buf: UnsafeCell::new([0; INPUT_SIZE]),
            head: AtomicUsize::new(0),
            tail: AtomicUsize::new(0),
        }
    }

    /// Put `b` in the ring, dropping it when the ring is full.
    fn input(&self, b: u8) {
        let head = self.head.load(Ordering::Relaxed);
        let tail = self.tail.load(Ordering::Acquire);
        if head.wrapping_sub(tail) >= INPUT_SIZE {
            return;
        }
        // SAFETY: as the struct's safety comment says, the producer is the
        // only writer of `buf`, and the count check above shows the
        // consumer has finished with the slot at this index.
        unsafe { (*self.buf.get())[head % INPUT_SIZE] = b };
        self.head.store(head.wrapping_add(1), Ordering::Release);
    }

    /// Whether the ring holds any byte, without taking one.
    fn is_empty(&self) -> bool {
        self.tail.load(Ordering::Relaxed) == self.head.load(Ordering::Acquire)
    }

    /// Take the oldest byte the ring holds, or `None` when it's empty.
    fn getb(&self) -> Option<u8> {
        let tail = self.tail.load(Ordering::Relaxed);
        let head = self.head.load(Ordering::Acquire);
        if tail == head {
            return None;
        }
        // SAFETY: as the struct's safety comment says, the consumer is the
        // only reader of `buf`, and the acquire load of `head` above sees
        // the producer's release store that wrote the slot at this index.
        let b = unsafe { (*self.buf.get())[tail % INPUT_SIZE] };
        self.tail.store(tail.wrapping_add(1), Ordering::Release);
        Some(b)
    }
}

static INPUT: Input = Input::new();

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

/// The reader [`getb`] puts to sleep while the input is empty.
static INPUT_RENDEZ: Rendez = Rendez::new();

/// Put `b` in the console input, as a driver's interrupt handler does.
/// Drops `b` when the ring is full, and wakes a reader [`getb`] put to
/// sleep on the empty input.  Safe to call from an interrupt handler.
///
/// The reset keys work whether or not anybody reads the input, and a reader
/// sees them too.
pub fn input(b: u8) {
    watch_for_reset(b);
    INPUT.input(b);
    INPUT_RENDEZ.wakeup();
}

/// Take the oldest byte from the console input, sleeping until one
/// arrives, or fail when the sleep is interrupted.  A user process reading the
/// console reaches this through the console's read path, and the sleep puts
/// the calling process to sleep until the byte arrives, so any process can
/// call it.
pub fn getb() -> crate::Result<u8> {
    loop {
        INPUT_RENDEZ.sleep(|| !INPUT.is_empty())?;
        if let Some(b) = INPUT.getb() {
            return Ok(b);
        }
    }
}

/// Take the oldest byte from the console input, or `None` when there is
/// none, without sleeping.
pub fn try_getb() -> Option<u8> {
    INPUT.getb()
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn bytes_come_out_in_the_order_they_went_in() {
        let input = Input::new();
        assert_eq!(input.getb(), None);
        input.input(b'a');
        input.input(b'b');
        input.input(b'c');
        assert_eq!(input.getb(), Some(b'a'));
        assert_eq!(input.getb(), Some(b'b'));
        assert_eq!(input.getb(), Some(b'c'));
        assert_eq!(input.getb(), None);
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

    #[test]
    fn the_ring_wraps_around_its_end() {
        let input = Input::new();
        for i in 0..INPUT_SIZE {
            input.input(i as u8);
        }
        for i in 0..100 {
            assert_eq!(input.getb(), Some(i as u8));
        }
        for i in 100..200 {
            input.input(i as u8);
        }
        for i in 100..INPUT_SIZE {
            assert_eq!(input.getb(), Some(i as u8));
        }
        for i in 100..200 {
            assert_eq!(input.getb(), Some(i as u8));
        }
        assert_eq!(input.getb(), None);
    }

    /// Half of a paste of twenty 80-character lines is still unread when its last
    /// byte arrives.
    #[test]
    fn a_paste_fits_while_its_reader_is_half_way() {
        let input = Input::new();
        let paste: std::vec::Vec<u8> = (0..20 * 81).map(|i| i as u8).collect();
        let mut taken = std::vec::Vec::new();
        for (n, &b) in paste.iter().enumerate() {
            input.input(b);
            if n % 2 == 1 {
                taken.extend(input.getb());
            }
        }
        taken.extend(core::iter::from_fn(|| input.getb()));
        assert_eq!(taken, paste);
    }

    #[test]
    fn a_full_ring_drops_rather_than_waiting() {
        let input = Input::new();
        for i in 0..INPUT_SIZE {
            input.input(i as u8);
        }
        input.input(0xFF);
        assert_eq!(input.getb(), Some(0));
        input.input(0xFE);
        assert_eq!(input.getb(), Some(1));
        for i in 2..INPUT_SIZE {
            assert_eq!(input.getb(), Some(i as u8));
        }
        assert_eq!(input.getb(), Some(0xFE));
        assert_eq!(input.getb(), None);
    }
}
