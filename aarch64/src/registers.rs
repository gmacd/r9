#![allow(non_upper_case_globals)]

// GPIO registers
pub const GPFSEL1: usize = 0x04; // GPIO function select register 1

/// GPIO pull up/down control register 0: two bits per pin, from bit 28, and
/// the value 00 is pull off.
pub const GPIO_PUP_PDN_CNTRL_REG0: usize = 0xe4;
