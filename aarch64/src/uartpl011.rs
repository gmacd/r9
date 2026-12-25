use crate::deviceutil::map_device_register;
use crate::io::{GpioPull, Mmio, delay};
use crate::registers::{GPPUD, GPPUDCLK0};
use crate::{mailbox, vm};
use port::Result;
use port::devcons::Uart;
use port::fdt::DeviceTree;
use port::mem::PhysRange;

#[cfg(not(test))]
use port::println;

// UART 0 (PL011) registers
#[allow(unused)]
pub const UART0_DR: usize = 0x00; // Data register
#[allow(unused)]
pub const UART0_FR: usize = 0x18; // Flag register
pub const UART0_IBRD: usize = 0x24; // Integer baud rate divisor
pub const UART0_FBRD: usize = 0x28; // Fractional baud rate divisor
pub const UART0_LCRH: usize = 0x2c; // Line control register
pub const UART0_CR: usize = 0x30; // Control register
pub const UART0_IMSC: usize = 0x38; // Interrupt mask set clear register
pub const UART0_ICR: usize = 0x44; // Interrupt clear register

#[allow(dead_code)]
pub struct Pl011Uart {
    gpio: Mmio,
    pl011: Mmio,
}

/// PL011 is the default in qemu (UART0), but a bit fiddly to use on a real
/// Raspberry Pi board, as it needs additional configuration in the config
/// and EEPROM (rpi4) to assign to the serial GPIO pins.
#[allow(dead_code)]
impl Pl011Uart {
    pub fn new(dt: &DeviceTree) -> Result<Pl011Uart> {
        let gpio_physrange = Self::find_gpio_physrange(dt)?;
        let gpio = match map_device_register(gpio_physrange, vm::PageSize::Page4K) {
            Ok(gpio) => gpio,
            Err(msg) => {
                println!("can't map gpio {msg:?}");
                return Err("can't create pl011");
            }
        };

        let pl011_physrange = Self::find_pl011_physrange(dt)?;
        let pl011 = match map_device_register(pl011_physrange, vm::PageSize::Page4K) {
            Ok(pl011) => pl011,
            Err(msg) => {
                println!("can't map pl011 {msg:?}");
                return Err("can't create pl011");
            }
        };

        Ok(Pl011Uart { gpio, pl011 })
    }

    fn find_gpio_physrange(dt: &DeviceTree) -> Result<PhysRange> {
        dt.find_compatible("brcm,bcm2835-gpio")
            .next()
            .and_then(|uart| dt.property_translated_reg_iter(uart).next())
            .and_then(|reg| reg.regblock())
            .map(|reg| PhysRange::from(&reg))
            .ok_or("can't find gpio")
    }

    fn find_pl011_physrange(dt: &DeviceTree) -> Result<PhysRange> {
        dt.find_compatible("arm,pl011")
            .next()
            .and_then(|uart| dt.property_translated_reg_iter(uart).next())
            .and_then(|reg| reg.regblock())
            .map(|reg| PhysRange::from(&reg))
            .ok_or("can't find pl011")
    }

    pub fn init(&self) {
        // Disable UART0
        self.pl011.write32(UART0_CR, 0);

        // Turn pull up/down off for pins 14/15 (tx/rx)
        self.gpiosetpull(14, GpioPull::Off);
        self.gpiosetpull(15, GpioPull::Off);

        // Clear interrupts
        self.pl011.write32(UART0_ICR, 0x7ff);

        // Set the uart clock rate to 3MHz
        let uart_clock_rate_hz = 3_000_000;
        mailbox::set_clock_rate(2, uart_clock_rate_hz, 0);

        // Set the baud rate via the integer and fractional baud rate regs
        let baud_rate = 115200;
        let baud_rate_divisor = (uart_clock_rate_hz as f32) / ((16 * baud_rate) as f32);
        let int_brd = baud_rate_divisor as u32;
        let frac_brd = (((baud_rate_divisor - (int_brd as f32)) * 64.0) + 0.5) as u32;
        self.pl011.write32(UART0_IBRD, int_brd);
        self.pl011.write32(UART0_FBRD, frac_brd);

        // Enable FIFOs (tx and rx), 8 bit
        self.pl011.write32(UART0_LCRH, 0x70);

        // Mask all interrupts
        self.pl011.write32(UART0_IMSC, 0x7f2);

        // Enable UART0, receive only
        self.pl011.write32(UART0_CR, 0x81);
    }

    fn gpiosetpull(&self, pin: u32, pull: GpioPull) {
        // The GPIO pull up/down bits are spread across consecutive registers GPPUDCLK0 to GPPUDCLK1
        // GPPUDCLK0: pins  0-31
        // GPPUDCLK1: pins 32-53
        let reg_offset = pin as usize / 32;
        // Number of bits to shift pull, in order to affect the required pin (just 1 bit)
        let pud_bit = 1 << (pin % 32);
        // Which GPPUDCLK register to use
        let gppudclk_reg = GPPUDCLK0 + reg_offset * 4;

        // You can't read the GPPUD registers, so to set the state we first set the PUD value we want...
        self.pl011.write32(GPPUD, pull as u32);
        // ...wait 150 cycles for it to set
        delay(150);
        // ...set the appropriate PUD bit
        self.pl011.write32(gppudclk_reg, pud_bit);
        // ...wait 150 cycles for it to set
        delay(150);
        // ...clear up
        self.pl011.write32(GPPUD, 0);
        self.pl011.write32(gppudclk_reg, 0);
    }
}

impl Uart for Pl011Uart {
    fn putb(&self, b: u8) {
        // Wait for UART to become ready to transmit.
        while self.pl011.read32(UART0_FR) & (1 << 5) != 0 {}
        self.pl011.write32(UART0_DR, b as u32);
    }

    fn getb(&self) -> Option<u8> {
        None
    }
}
