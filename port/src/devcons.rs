//! The console: output goes to the UART [`Console::set_uart`] registers,
//! under the console lock; input is a ring buffer that drivers fill from
//! their interrupt handlers, or from a process that polls, with [`input`],
//! and readers take the oldest byte with [`getb`], which sleeps on a
//! [`Rendez`] until one arrives, or with [`try_getb`], which does not.
//! [`input`] wakes the sleeper after it puts the byte in, so a reader never
//! misses a byte.

use crate::mcslock::IrqLock;
use crate::sleep::Rendez;
use core::cell::UnsafeCell;
use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};

pub trait Uart: Sync {
    fn putb(&self, b: u8);
    fn getb(&self) -> Option<u8>;
}

static CONS: IrqLock<Option<&'static dyn Uart>> = IrqLock::new("cons", None);

/// Console is what should be used in almost all cases, as it ensures threadsafe
/// use of the console.
pub struct Console;

impl Console {
    /// Set the UART the console writes to.  The caller builds the UART
    /// outside the console lock and passes a plain shared reference, so a
    /// UART that fails to build can still print.
    pub fn set_uart(uart: &'static dyn Uart) {
        CONS.with(|cons| *cons = Some(uart));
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
        if let Some(uart) = *cons {
            for &b in bytes {
                putb(uart, b);
            }
        }
    });
}

pub fn print(args: fmt::Arguments) {
    // XXX: Just for testing.
    use fmt::Write;
    CONS.with(|cons| {
        if let Some(uart) = *cons {
            let mut writer = UartWriter { uart };
            let _ = writer.write_fmt(args);
        }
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

/// The input ring holds this many bytes.
const INPUT_SIZE: usize = 256;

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

/// The reader [`getb`] puts to sleep while the input is empty.
static INPUT_RENDEZ: Rendez = Rendez::new();

/// Put `b` in the console input, as a driver's interrupt handler does.
/// Drops `b` when the ring is full, and wakes a reader [`getb`] put to
/// sleep on the empty input.  Safe to call from an interrupt handler.
pub fn input(b: u8) {
    INPUT.input(b);
    INPUT_RENDEZ.wakeup();
}

/// Take the oldest byte from the console input, sleeping until one
/// arrives.  A user process reading the console reaches this through the
/// console's read path, and the sleep puts the calling process to sleep
/// until the byte arrives, so any process can call it.
pub fn getb() -> u8 {
    loop {
        INPUT_RENDEZ.sleep(|| !INPUT.is_empty());
        if let Some(b) = INPUT.getb() {
            return b;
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
