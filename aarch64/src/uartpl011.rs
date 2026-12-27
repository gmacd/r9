//! Driver for the Arm PrimeCell PL011 UART (Arm DDI 0183).
//!
//! The baud rate is left to firmware or the machine: QEMU's `virt` machine
//! and the Raspberry Pi's firmware set it before this driver runs.

use port::Result;
use port::devcons::Uart;
use port::fdt::{DeviceTree, Node};

use crate::deviceutil::{Registers, map_device_register};
use crate::io::Mmio;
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

/// UART Line Control Register, offset 0x02C.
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
        while self.getb().is_some() {}
        self.uart.write32(UARTICR, UARTICR_ALL);
    }

    /// Wait until every byte written has been sent.
    pub fn flush(&self) {
        while self.uart.read32(UARTFR) & UARTFR_BUSY != 0 {
            core::hint::spin_loop();
        }
    }

    /// Pass every byte the receive FIFO holds to the console's input.
    pub fn drain_input(&self) {
        self.drain(port::devcons::input);
    }
}

impl<R: Registers> Pl011<R> {
    /// Interrupt when the receive FIFO is an eighth full, which leaves the most
    /// room for what arrives before the interrupt is taken, and when bytes have
    /// waited in it for the receive timeout.
    pub fn enable_receive_interrupt(&self) {
        let levels = self.uart.read32(UARTIFLS);
        self.uart.write32(UARTIFLS, levels & !UARTIFLS_RXIFLSEL);
        self.uart.write32(UARTIMSC, UARTIMSC_RXIM | UARTIMSC_RTIM);
    }

    /// Clear the receive and receive-timeout interrupts, then pass every byte the
    /// receive FIFO holds to `input`.  A byte that arrives once the FIFO is empty
    /// raises a new interrupt, which clearing them last could lose.
    fn drain(&self, input: impl Fn(u8)) {
        self.uart.write32(UARTICR, UARTICR_RXIC | UARTICR_RTIC);
        while self.uart.read32(UARTFR) & UARTFR_RXFE == 0 {
            input(self.uart.read32(UARTDR) as u8);
        }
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
        if self.uart.read32(UARTFR) & UARTFR_RXFE == 0 {
            Some(self.uart.read32(UARTDR) as u8)
        } else {
            None
        }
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
    }

    impl FakeUart {
        fn new(fifo: &[u8], late: Option<u8>) -> Self {
            Self {
                fifo: RefCell::new(fifo.iter().copied().collect()),
                late: Cell::new(late),
                raised: Cell::new(UARTICR_RXIC),
                writes: RefCell::new(vec![]),
            }
        }
    }

    impl Registers for FakeUart {
        fn read32(&self, offset: usize) -> u32 {
            let mut fifo = self.fifo.borrow_mut();
            match offset {
                UARTDR => u32::from(fifo.pop_front().unwrap()),
                UARTFR if !fifo.is_empty() => 0,
                UARTFR => {
                    if let Some(b) = self.late.take() {
                        fifo.push_back(b);
                        self.raised.set(self.raised.get() | UARTICR_RTIC);
                    }
                    UARTFR_RXFE
                }
                UARTIFLS => 0b010_010,
                _ => panic!("a read of {offset:#x}"),
            }
        }

        fn write32(&self, offset: usize, value: u32) {
            self.writes.borrow_mut().push((offset, value));
            if offset == UARTICR {
                self.raised.set(self.raised.get() & !value);
            }
        }

        fn map(&self, _range: PhysRange) -> Result<Self> {
            Err("nothing to map")
        }
    }

    #[test]
    fn a_byte_that_arrives_as_the_fifo_empties_still_interrupts() {
        let uart = Pl011 { uart: FakeUart::new(b"ping", Some(b'!')) };
        let input = RefCell::new(vec![]);
        uart.drain(|b| input.borrow_mut().push(b));
        assert_eq!(*input.borrow(), b"ping");
        assert_eq!(uart.uart.raised.get(), UARTICR_RTIC);
        uart.drain(|b| input.borrow_mut().push(b));
        assert_eq!(*input.borrow(), b"ping!");
        assert_eq!(uart.uart.raised.get(), 0);
    }

    #[test]
    fn it_interrupts_at_an_eighth_full_and_on_the_timeout() {
        let uart = Pl011 { uart: FakeUart::new(b"", None) };
        uart.enable_receive_interrupt();
        assert_eq!(*uart.uart.writes.borrow(), [(0x034, 0b000_010), (0x038, 0b101_0000)]);
    }
}
