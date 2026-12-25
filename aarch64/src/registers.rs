#![allow(non_upper_case_globals)]

// GPIO registers
pub const GPFSEL1: usize = 0x04; // GPIO function select register 1
pub const GPPUD: usize = 0x94; // GPIO pin pull up/down enable
pub const GPPUDCLK0: usize = 0x98; // GPIO pin pull up/down enable clock 0

/// GPIO pull up/down control register 0, which BCM2711 has in place of the
/// BCM2835's GPPUD and GPPUDCLK0: two bits per pin, from bit 28, and the
/// value 00 is pull off.
pub const GPIO_PUP_PDN_CNTRL_REG0: usize = 0xe4;
