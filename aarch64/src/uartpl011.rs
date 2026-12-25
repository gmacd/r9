//! Driver for the Arm PrimeCell PL011 UART (Arm DDI 0183).
//!
//! The baud rate is left to firmware or the machine: QEMU's `virt` machine
//! and the Raspberry Pi's firmware set it before this driver runs.

use port::Result;
use port::devcons::Uart;
use port::fdt::DeviceTree;

use crate::deviceutil::map_device_register;
use crate::io::Mmio;
use crate::vm;

/// UART Data Register, offset 0x000: reading takes a byte from the receive
/// FIFO, writing puts a byte in the transmit FIFO.
const UARTDR: usize = 0x000;

/// UART Flag Register, offset 0x018.
const UARTFR: usize = 0x018;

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

/// The first PL011 in the device tree, mapped as device memory.
pub struct Pl011 {
    uart: Mmio,
}

impl Pl011 {
    pub fn new(dt: &DeviceTree) -> Result<Pl011> {
        let physrange = dt.find_compatible_reg("arm,pl011", 0).ok_or("can't find pl011")?;
        let uart = map_device_register(physrange, vm::PageSize::Page4K)?;
        Ok(Pl011 { uart })
    }

    /// The PL011's interrupt, from its device tree node: the node's
    /// `interrupts` property holds a GIC interrupt's three cells, type,
    /// number and flags, and the type is an SPI (0), whose GIC interrupt ID
    /// is 32 plus its number.
    pub fn find_intid(dt: &DeviceTree) -> Result<usize> {
        let node = dt.find_compatible("arm,pl011").next().ok_or("can't find pl011")?;
        let interrupts = dt.property(&node, "interrupts").ok_or("pl011 has no interrupts")?;
        let mut cells = dt.property_value_as_u32_iter(&interrupts);
        match (cells.next(), cells.next()) {
            (Some(0), Some(n)) => Ok(32 + n as usize),
            _ => Err("pl011's interrupt isn't an SPI"),
        }
    }

    /// Set 8 data bits with the FIFOs enabled and enable the UART for
    /// transmit and receive.  The baud rate is left as firmware set it.  The
    /// UART is disabled while the line control register is written, as the
    /// TRM requires.
    pub fn init(&self) {
        self.uart.write32(UARTCR, 0);
        self.uart.write32(UARTICR, UARTICR_ALL);
        self.uart.write32(UARTLCR_H, UARTLCR_H_FEN | UARTLCR_H_WLEN_8);
        self.uart.write32(UARTCR, UARTCR_UARTEN | UARTCR_TXE | UARTCR_RXE);
    }

    /// Interrupt on every received byte and on the receive timeout.
    pub fn enable_receive_interrupt(&self) {
        self.uart.write32(UARTIMSC, UARTIMSC_RXIM | UARTIMSC_RTIM);
    }

    /// Pass every byte the receive FIFO holds to the console's input, then
    /// clear the receive and receive-timeout interrupts.
    pub fn drain_input(&self) {
        while self.uart.read32(UARTFR) & UARTFR_RXFE == 0 {
            let b = self.uart.read32(UARTDR) as u8;
            port::devcons::input(b);
        }
        self.uart.write32(UARTICR, UARTICR_RXIC | UARTICR_RTIC);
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
