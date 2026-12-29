//! Driver for the Arm PrimeCell PL011 UART (Arm DDI 0183).
//!
//! The baud rate is left to firmware or the machine, which set it before this
//! driver runs, but for a UART that nothing has set up: see
//! [`Pl011::set_baud_rate`].

use port::Result;
use port::devcons::Uart;
use port::fdt::{DeviceTree, Node};

use crate::deviceutil::{Registers, map_device_register};
use crate::io::Mmio;
use crate::timer::Wait;
use crate::vm;

/// UART Data Register, offset 0x000: reading takes a byte from the receive
/// FIFO, writing puts a byte in the transmit FIFO.
const UARTDR: usize = 0x000;

/// UART Flag Register, offset 0x018.
const UARTFR: usize = 0x018;

/// UARTFR bit 3, BUSY: the UART is sending.
const UARTFR_BUSY: u32 = 1 << 3;

/// UARTFR bit 4, RXFE: the receive FIFO is empty.
const UARTFR_RXFE: u32 = 1 << 4;

/// UARTFR bit 5, TXFF: the transmit FIFO is full.
const UARTFR_TXFF: u32 = 1 << 5;

/// UART Integer Baud Rate Register, offset 0x024: bits 15:0 are the whole part
/// of the divisor.
const UARTIBRD: usize = 0x024;

/// UART Fractional Baud Rate Register, offset 0x028: bits 5:0 are the 64ths of
/// the divisor.
const UARTFBRD: usize = 0x028;

/// UART Line Control Register, offset 0x02C.  A write to it is what makes new
/// baud rate divisors take effect.
const UARTLCR_H: usize = 0x02C;

/// UARTLCR_H bit 4, FEN: enable the transmit and receive FIFOs.
const UARTLCR_H_FEN: u32 = 1 << 4;

/// UARTLCR_H bits 6:5, WLEN: word length, 0b11 selects 8 data bits.
const UARTLCR_H_WLEN_8: u32 = 0b11 << 5;

/// UART Control Register, offset 0x030.
const UARTCR: usize = 0x030;

/// UARTCR bit 0, UARTEN: enable the UART.
const UARTCR_UARTEN: u32 = 1 << 0;

/// UARTCR bit 8, TXE: enable the transmit path.
const UARTCR_TXE: u32 = 1 << 8;

/// UARTCR bit 9, RXE: enable the receive path.
const UARTCR_RXE: u32 = 1 << 9;

/// UART Interrupt FIFO Level Select Register, offset 0x034.
const UARTIFLS: usize = 0x034;

/// UARTIFLS bits 5:3, RXIFLSEL: how full the receive FIFO is when it interrupts.
/// 0 is an eighth.
const UARTIFLS_RXIFLSEL: u32 = 0b111 << 3;

/// UART Interrupt Mask Set or Clear register, offset 0x038.
const UARTIMSC: usize = 0x038;

/// UARTIMSC bit 4, RXIM: unmask the receive interrupt.
const UARTIMSC_RXIM: u32 = 1 << 4;

/// UARTIMSC bit 6, RTIM: unmask the receive-timeout interrupt.
const UARTIMSC_RTIM: u32 = 1 << 6;

/// UART Interrupt Clear Register, offset 0x044: writing a 1 clears the
/// matching interrupt.
const UARTICR: usize = 0x044;

/// UARTICR bit 4, RXIC: clear the receive interrupt.
const UARTICR_RXIC: u32 = 1 << 4;

/// UARTICR bit 6, RTIC: clear the receive-timeout interrupt.
const UARTICR_RTIC: u32 = 1 << 6;

/// Every interrupt UARTICR can clear.
const UARTICR_ALL: u32 = 0x7ff;

/// The console's baud rate.
const BAUD: u64 = 115_200;

/// How long a running UART gets to send what it holds, which takes 3 ms.  It may be given more
/// meanwhile.
const SEND_LIMIT_NS: u64 = 10_000_000;

/// The baud rate divisor, in whole and 64ths, of a UART whose clock runs at
/// `clock_hz`: the clock over 16 times the baud rate, to the nearest 64th.
fn baud_divisors(clock_hz: u32) -> Result<(u32, u32)> {
    let in_64ths = (u64::from(clock_hz) * 4 + BAUD / 2) / BAUD;
    let (whole, fraction) = ((in_64ths / 64) as u32, (in_64ths % 64) as u32);
    if (1..=0xfffe).contains(&whole) {
        Ok((whole, fraction))
    } else {
        Err("the uart's clock doesn't suit the baud rate")
    }
}

/// The console's PL011, mapped as device memory.
pub struct Pl011<R = Mmio> {
    uart: R,
}

impl Pl011 {
    /// Build the driver from the console's device tree node.
    pub fn new(dt: &DeviceTree, uart: Node) -> Result<Pl011> {
        let physrange = dt.node_reg(uart, 0).ok_or("pl011 has no reg")?;
        let uart = map_device_register(physrange, vm::PageSize::Page4K)?;
        Ok(Pl011 { uart })
    }

    /// Pass every byte the receive FIFO holds to the console's input.
    pub fn drain_input(&self) {
        self.drain(|next| port::devcons::receive(next));
    }
}

impl<R: Registers> Pl011<R> {
    /// Enable the UART for transmit and receive.  A UART that is already
    /// running keeps the line settings and FIFOs firmware gave it, because
    /// they can't be changed while the early console's last bytes are still
    /// being sent.  One that is not is set to 8 data bits with the FIFOs
    /// enabled.  Bytes received before this are noise from power-on, and are
    /// dropped.  Every interrupt is masked.
    pub fn init(&self) {
        self.uart.write32(UARTIMSC, 0);
        let control = self.uart.read32(UARTCR);
        if control & UARTCR_UARTEN == 0 {
            self.uart.write32(UARTLCR_H, UARTLCR_H_FEN | UARTLCR_H_WLEN_8);
        }
        self.uart.write32(UARTCR, control | UARTCR_UARTEN | UARTCR_TXE | UARTCR_RXE);
        while self.uart.read32(UARTFR) & UARTFR_RXFE == 0 {
            self.uart.read32(UARTDR);
        }
        self.uart.write32(UARTICR, UARTICR_ALL);
    }

    /// Set the baud rate to 115200, given the rate of the UART's clock, which
    /// must be on.  A UART that is running is stopped once it has sent what it
    /// holds, or after a time limit if it can't.  [`Pl011::init`] must follow: it
    /// writes the line control register, which the divisors wait for, and
    /// starts the UART.
    pub fn set_baud_rate(&self, clock_hz: u32, wait: &Wait<'_>) -> Result<()> {
        let (whole, fraction) = baud_divisors(clock_hz)?;
        self.flush(wait);
        self.uart.write32(UARTCR, 0);
        self.uart.write32(UARTLCR_H, 0);
        self.uart.write32(UARTIBRD, whole);
        self.uart.write32(UARTFBRD, fraction);
        Ok(())
    }

    /// Wait until every byte written before this has been sent.  The UART stays busy for as long
    /// as other CPUs print, so the wait has a limit, in which it sends all that it holds.
    pub fn flush(&self, wait: &Wait<'_>) {
        wait(SEND_LIMIT_NS, &mut || self.uart.read32(UARTFR) & UARTFR_BUSY == 0);
    }

    /// Interrupt when the receive FIFO is an eighth full, which leaves the most
    /// room for what arrives before the interrupt is taken, and when bytes have
    /// waited in it for the receive timeout.
    pub fn enable_receive_interrupt(&self) {
        let levels = self.uart.read32(UARTIFLS);
        self.uart.write32(UARTIFLS, levels & !UARTIFLS_RXIFLSEL);
        self.uart.write32(UARTIMSC, UARTIMSC_RXIM | UARTIMSC_RTIM);
    }

    /// Clear the receive and receive-timeout interrupts, then pass every byte the
    /// receive FIFO holds to `receive`, which takes them until there is none.  A byte
    /// that arrives once the FIFO is empty raises a new interrupt, which clearing them
    /// last could lose.
    fn drain(&self, receive: impl FnOnce(&dyn Fn() -> Option<u8>)) {
        self.uart.write32(UARTICR, UARTICR_RXIC | UARTICR_RTIC);
        receive(&|| self.take_byte());
    }

    /// The next byte in the receive FIFO, if it holds one.
    fn take_byte(&self) -> Option<u8> {
        let is_empty = self.uart.read32(UARTFR) & UARTFR_RXFE != 0;
        (!is_empty).then(|| self.uart.read32(UARTDR) as u8)
    }
}

impl Uart for Pl011 {
    fn putb(&self, b: u8) {
        while self.uart.read32(UARTFR) & UARTFR_TXFF != 0 {
            core::hint::spin_loop();
        }
        self.uart.write32(UARTDR, b as u32);
    }

    fn getb(&self) -> Option<u8> {
        self.take_byte()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use port::mem::PhysRange;
    use std::cell::{Cell, RefCell};
    use std::collections::VecDeque;

    /// A PL011 that receives `late` just after its FIFO was seen to be empty.
    struct FakeUart {
        fifo: RefCell<VecDeque<u8>>,
        late: Cell<Option<u8>>,
        raised: Cell<u32>,
        writes: RefCell<Vec<(usize, u32)>>,
        control: Cell<u32>,
        busy: Cell<bool>,
    }

    impl FakeUart {
        fn new(fifo: &[u8], late: Option<u8>) -> Self {
            Self {
                fifo: RefCell::new(fifo.iter().copied().collect()),
                late: Cell::new(late),
                raised: Cell::new(UARTICR_RXIC),
                writes: RefCell::new(vec![]),
                control: Cell::new(0),
                busy: Cell::new(false),
            }
        }
    }

    impl Registers for FakeUart {
        fn read32(&self, offset: usize) -> u32 {
            let mut fifo = self.fifo.borrow_mut();
            match offset {
                UARTDR => u32::from(fifo.pop_front().unwrap()),
                UARTFR if self.busy.get() => UARTFR_BUSY,
                UARTFR if !fifo.is_empty() => 0,
                UARTFR => {
                    if let Some(b) = self.late.take() {
                        fifo.push_back(b);
                        self.raised.set(self.raised.get() | UARTICR_RTIC);
                    }
                    UARTFR_RXFE
                }
                UARTIFLS => 0b010_010,
                UARTCR => self.control.get(),
                _ => panic!("a read of {offset:#x}"),
            }
        }

        fn write32(&self, offset: usize, value: u32) {
            self.writes.borrow_mut().push((offset, value));
            match offset {
                UARTICR => self.raised.set(self.raised.get() & !value),
                UARTCR => self.control.set(value),
                UARTIBRD | UARTFBRD | UARTLCR_H => {
                    assert_eq!(self.control.get() & UARTCR_UARTEN, 0, "{offset:#x} while enabled");
                }
                _ => {}
            }
        }

        fn map(&self, _range: PhysRange) -> Result<Self> {
            Err("nothing to map")
        }
    }

    #[test]
    fn a_byte_that_arrives_as_the_fifo_empties_still_interrupts() {
        let uart = Pl011 { uart: FakeUart::new(b"ping", Some(b'!')) };
        let mut input = vec![];
        uart.drain(|next| input.extend(core::iter::from_fn(next)));
        assert_eq!(input, b"ping");
        assert_eq!(uart.uart.raised.get(), UARTICR_RTIC);
        uart.drain(|next| input.extend(core::iter::from_fn(next)));
        assert_eq!(input, b"ping!");
        assert_eq!(uart.uart.raised.get(), 0);
    }

    #[test]
    fn baud_divisors_are_to_the_nearest_64th() {
        assert_eq!(baud_divisors(50_000_000), Ok((27, 8)));
        assert_eq!(baud_divisors(48_000_000), Ok((26, 3)));
        assert_eq!(baud_divisors(115_200 * 16), Ok((1, 0)));
        assert!(baud_divisors(0).is_err());
        assert!(baud_divisors(1_000_000).is_err());
        assert_eq!(baud_divisors(u32::MAX), Ok((2330, 11)));
    }

    /// The line control register is written last, with the UART stopped.
    #[test]
    fn a_new_baud_rate_takes_effect_before_the_uart_starts() {
        for (control, sends) in [(0, true), (0xc301, true), (0xc301, false)] {
            let uart = Pl011 { uart: FakeUart::new(b"noise", None) };
            uart.uart.control.set(control);
            uart.uart.busy.set(control != 0);
            let wait = |limit, done: &mut dyn FnMut() -> bool| {
                assert_eq!(limit, 10_000_000);
                assert_eq!(done(), control == 0);
                uart.uart.busy.set(!sends);
                done()
            };
            assert_eq!(uart.set_baud_rate(50_000_000, &wait), Ok(()));
            uart.uart.busy.set(false);
            uart.init();
            let expected = [
                (0x030, 0),
                (0x02c, 0),
                (0x024, 27),
                (0x028, 8),
                (0x038, 0),
                (0x02c, 0x70),
                (0x030, 0x301),
                (0x044, 0x7ff),
            ];
            assert_eq!(*uart.uart.writes.borrow(), expected);
            assert!(uart.uart.fifo.borrow().is_empty());
        }
    }

    /// A UART that other CPUs keep busy does not hold up the reset.
    #[test]
    fn a_flush_ends_while_others_print() {
        let uart = Pl011 { uart: FakeUart::new(b"", None) };
        uart.uart.busy.set(true);
        let looks = Cell::new(0);
        uart.flush(&|limit, done| {
            assert_eq!(limit, 10_000_000);
            looks.set((0..3).take_while(|_| !done()).count());
            false
        });
        assert_eq!(looks.get(), 3);
    }

    #[test]
    fn a_running_uart_keeps_its_line_settings_without_a_new_baud_rate() {
        let uart = Pl011 { uart: FakeUart::new(b"", None) };
        uart.uart.control.set(UARTCR_UARTEN);
        uart.init();
        assert_eq!(*uart.uart.writes.borrow(), [(0x038, 0), (0x030, 0x301), (0x044, 0x7ff)]);
    }

    #[test]
    fn it_interrupts_at_an_eighth_full_and_on_the_timeout() {
        let uart = Pl011 { uart: FakeUart::new(b"", None) };
        uart.enable_receive_interrupt();
        assert_eq!(*uart.uart.writes.borrow(), [(0x034, 0b000_010), (0x038, 0b101_0000)]);
    }
}
