use port::Result;
use port::devcons::Uart;
use port::fdt::DeviceTree;
use port::mem::PhysRange;

use crate::deviceutil::map_device_register;
use crate::io::Mmio;
use crate::registers::{GPFSEL1, GPIO_PUP_PDN_CNTRL_REG0};
use crate::vm;

#[cfg(not(test))]
use port::println;

// AUX registers, offset from aux_reg
pub const AUX_ENABLE: usize = 0x04; // AUX enable register (Mini Uart, SPIs)

// UART1 registers, offset from miniuart_reg
pub const AUX_MU_IO: usize = 0x00; // AUX IO data register
pub const AUX_MU_IER: usize = 0x04; // Mini Uart interrupt enable register
pub const AUX_MU_IIR: usize = 0x08; // Mini Uart interrupt identify register
pub const AUX_MU_LCR: usize = 0x0c; // Mini Uart line control register
pub const AUX_MU_MCR: usize = 0x10; // Mini Uart line control register
pub const AUX_MU_LSR: usize = 0x14; // Mini Uart line status register
pub const AUX_MU_CNTL: usize = 0x20; // Mini Uart control register
pub const AUX_MU_BAUD: usize = 0x28; // Mini Uart baudrate register

/// The clock the mini UART's baud rate divider runs from.
const UART_CLOCK: u32 = 500_000_000;

/// The baud rate the console runs at.
const BAUDRATE: u32 = 115_200;

/// The value for the mini UART's baud rate register: the clock divided by
/// eight times the baud rate, minus one.  The pre-MMU code in
/// `crate::pre_mmu` sets the same divisor, so both share this value.
pub const BAUD_REG: u32 = (UART_CLOCK / (BAUDRATE * 8)) - 1;

/// Bit 0 of AUX_MU_LSR: the receive FIFO holds a byte.
const LSR_DATA_READY: u32 = 1;

/// Bit 0 of AUX_MU_IER: raise the interrupt when the receive FIFO holds a
/// byte.  The BCM2711 manual swaps the two enable bits, but QEMU and Linux
/// agree it is bit 0.
const IER_RECEIVE: u32 = 1;

/// The pull control bits of GPIO pins 14 and 15, the mini UART's TX and RX.
const UART_PINS_PULL: u32 = 0xf << 28;

/// MiniUart is assigned to UART1 on the Raspberry Pi.  It is easier to use with
/// real hardware, as it requires no additional configuration.  Conversely, it's
/// harded to use with QEMU, as it can't be used with the `nographic` switch.
pub struct MiniUart {
    pub gpio: Mmio,
    pub aux: Mmio,
    pub miniuart: Mmio,
}

impl MiniUart {
    pub fn new_with_map_ranges(dt: &DeviceTree) -> Result<MiniUart> {
        let gpio_physrange = Self::find_gpio_physrange(dt)?;
        let gpio = match map_device_register(gpio_physrange, vm::PageSize::Page4K) {
            Ok(gpio) => gpio,
            Err(msg) => {
                println!("can't map gpio {msg:?}");
                return Err("can't create miniuart");
            }
        };

        let aux_physrange = Self::find_aux_physrange(dt)?;
        let aux = match map_device_register(aux_physrange, vm::PageSize::Page4K) {
            Ok(aux) => aux,
            Err(msg) => {
                println!("can't map aux {msg:?}");
                return Err("can't create miniuart");
            }
        };

        let miniuart_physrange = Self::find_miniuart_physrange(dt)?;
        let miniuart = match map_device_register(miniuart_physrange, vm::PageSize::Page4K) {
            Ok(miniuart) => miniuart,
            Err(msg) => {
                println!("can't map miniuart {msg:?}");
                return Err("can't create miniuart");
            }
        };

        Ok(MiniUart { gpio, aux, miniuart })
    }

    /// Bcm2835 and bcm2711 are essentially the same for our needs here.
    /// If fdt.rs supported aliases well, we could try to just look up 'gpio'.
    ///
    /// The range is a whole page: the device tree gives the GPIO block a
    /// length of 0xb4, but the pull control register at 0xe4 is past it,
    /// and a mapping bounds its register offsets by the range it was asked
    /// for.
    fn find_gpio_physrange(dt: &DeviceTree) -> Result<PhysRange> {
        dt.find_compatible_reg("brcm,bcm2835-gpio", 0)
            .or_else(|| dt.find_compatible_reg("brcm,bcm2711-gpio", 0))
            .map(|range| range.round(vm::PageSize::Page4K.size()))
            .ok_or("can't find gpio")
    }

    /// Find a compatible aux
    fn find_aux_physrange(dt: &DeviceTree) -> Result<PhysRange> {
        dt.find_compatible_reg("brcm,bcm2835-aux", 0).ok_or("can't find aux")
    }

    /// Find a compatible miniuart
    fn find_miniuart_physrange(dt: &DeviceTree) -> Result<PhysRange> {
        dt.find_compatible_reg("brcm,bcm2835-aux-uart", 0).ok_or("can't find miniuart")
    }

    /// The mini UART's interrupt, from its device tree node: the node's
    /// `interrupts` property holds a GIC interrupt's three cells, type,
    /// number and flags, and the type is an SPI (0), whose GIC interrupt ID
    /// is 32 plus its number.
    pub fn find_intid(dt: &DeviceTree) -> Result<usize> {
        let node =
            dt.find_compatible("brcm,bcm2835-aux-uart").next().ok_or("can't find miniuart")?;
        let interrupts = dt.property(&node, "interrupts").ok_or("miniuart has no interrupts")?;
        let mut cells = dt.property_value_as_u32_iter(&interrupts);
        match (cells.next(), cells.next()) {
            (Some(0), Some(n)) => Ok(32 + n as usize),
            _ => Err("miniuart's interrupt isn't an SPI"),
        }
    }

    /// Interrupt whenever the receive FIFO holds a byte.
    pub fn enable_receive_interrupt(&self) {
        self.miniuart.write32(AUX_MU_IER, IER_RECEIVE);
    }

    /// Pass every byte the receive FIFO holds to the console's input.  The
    /// receive interrupt is level-triggered, and drops once the FIFO is
    /// empty, so draining it ends the interrupt.
    pub fn drain_input(&self) {
        while self.miniuart.read32(AUX_MU_LSR) & LSR_DATA_READY != 0 {
            let b = self.miniuart.read32(AUX_MU_IO) as u8;
            port::devcons::input(b);
        }
    }

    pub fn init(&self) {
        // Set GPIO pins 14 and 15 to be used for UART1.  This is done by
        // setting the appropriate flags in GPFSEL1 to ALT5, which is
        // represented by the 0b010
        let mut gpfsel1 = self.gpio.read32(GPFSEL1);
        gpfsel1 &= !((7 << 12) | (7 << 15));
        gpfsel1 |= (2 << 12) | (2 << 15);
        self.gpio.write32(GPFSEL1, gpfsel1);

        let pup_pdn = self.gpio.read32(GPIO_PUP_PDN_CNTRL_REG0);
        self.gpio.write32(GPIO_PUP_PDN_CNTRL_REG0, pup_pdn & !UART_PINS_PULL);

        // Enable mini uart - required to write to its registers
        self.aux.write32(AUX_ENABLE, self.aux.read32(AUX_ENABLE) | 1);
        self.miniuart.write32(AUX_MU_CNTL, 0);
        // 8-bit
        self.miniuart.write32(AUX_MU_LCR, 3);
        self.miniuart.write32(AUX_MU_MCR, 0);
        // Disable interrupts
        self.miniuart.write32(AUX_MU_IER, 0);
        // Clear receive/transmit FIFOs
        self.miniuart.write32(AUX_MU_IIR, 0xc6);

        // We want 115200 baud.  This is calculated as:
        //   system_clock_freq / (8 * (baudrate_reg + 1))
        // For now we're making assumptions about the clock frequency
        // TODO Get the clock freq via the mailbox, and update if it changes.
        self.miniuart.write32(AUX_MU_BAUD, BAUD_REG);

        // Finally enable transmit
        self.miniuart.write32(AUX_MU_CNTL, 3);
    }
}

impl Uart for MiniUart {
    fn putb(&self, b: u8) {
        // Wait for UART to become ready to transmit
        while self.miniuart.read32(AUX_MU_LSR) & (1 << 5) == 0 {
            core::hint::spin_loop();
        }
        self.miniuart.write32(AUX_MU_IO, b as u32);
    }

    fn getb(&self) -> Option<u8> {
        if self.miniuart.read32(AUX_MU_LSR) & LSR_DATA_READY != 0 {
            Some(self.miniuart.read32(AUX_MU_IO) as u8)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_baud_register_divides_the_clock_down_to_the_baud_rate() {
        assert_eq!(BAUD_REG, 541);
        assert!((UART_CLOCK / ((BAUD_REG + 1) * 8)) >= BAUDRATE);
    }
}
