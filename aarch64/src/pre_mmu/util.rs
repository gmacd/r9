// Functions to be called in early bootup phase, typically before the MMU has been enabled.
// This shouldn't normally be used for anything other than debugging at very early init.

use core::cell::SyncUnsafeCell;
use core::ops::{BitAndAssign, BitOrAssign};
use core::ptr::{read_volatile, write_volatile};

use crate::console::{self, Kind};
use crate::param::EARLY_CONSOLE_VA;
use port::fdt::DeviceTree;
use port::mem::PAGE_SIZE_4K;

const MMIO_BASE: usize = 0xfe000000;
const AUX: usize = MMIO_BASE + 0x00215000;
const AUX_ENABLES: usize = AUX + 0x04;
const GPIO: usize = MMIO_BASE + 0x00200000;
const GPFSEL1: usize = GPIO + 0x04;
const GPIO_PUP_PDN_CNTRL_REG0: usize = GPIO + 0xe4;

const MU_IO: usize = 0x00;
const MU_IER: usize = 0x04;
const MU_IIR: usize = 0x08;
const MU_LCR: usize = 0x0c;
const MU_MCR: usize = 0x10;
const MU_LSR: usize = 0x14;
const MU_CNTL: usize = 0x20;
const MU_BAUD: usize = 0x28;
const MU_LSR_THRE: u32 = 1 << 5;

const PL011_DR: usize = 0x00;
const PL011_FR: usize = 0x18;
const PL011_FR_TXFF: u32 = 1 << 5;

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum EarlyUart {
    None,
    MiniUart,
    Pl011,
}

static EARLY_UART: SyncUnsafeCell<(EarlyUart, usize)> = SyncUnsafeCell::new((EarlyUart::None, 0));

/// The early console's kind, and the physical base of its registers.  The
/// pre-MMU putc writes through the physical base; `init_vm` maps the page of
/// registers at a fixed kernel virtual address, and the console writes
/// through that once the MMU is on.
pub(crate) fn early_uart() -> (EarlyUart, usize) {
    unsafe { *EARLY_UART.get() }
}

/// Whether the early console chose a UART.
pub(crate) fn early_uart_chosen() -> bool {
    early_uart().0 != EarlyUart::None
}

/// The virtual address of the early console's registers, once the MMU is on.
/// `init_vm` maps the page containing the UART's registers at
/// `EARLY_CONSOLE_VA`, so the register the pre-MMU code reaches at `base` is
/// at this address plus the offset of `base` within its page.
pub(crate) fn early_uart_va(base: usize) -> usize {
    EARLY_CONSOLE_VA + (base & (PAGE_SIZE_4K - 1))
}

/// Write one byte to the early console of `kind`, whose registers start at
/// `base`.  The pre-MMU putc passes the physical base; the post-MMU console
/// passes [`early_uart_va`].  Only the base differs.
pub(crate) fn putb(kind: EarlyUart, base: usize, b: u8) {
    match kind {
        EarlyUart::MiniUart => unsafe {
            while read_volatile((base + MU_LSR) as *const u32) & MU_LSR_THRE == 0 {
                core::hint::spin_loop();
            }
            write_volatile((base + MU_IO) as *mut u32, b as u32);
        },
        EarlyUart::Pl011 => unsafe {
            while read_volatile((base + PL011_FR) as *const u32) & PL011_FR_TXFF != 0 {
                core::hint::spin_loop();
            }
            write_volatile((base + PL011_DR) as *mut u32, b as u32);
        },
        EarlyUart::None => {}
    }
}

/// Choose the early console from the device tree at `dtb_pa` and initialise it.
/// The choice is the one the full console makes, [`console::choose`].  With no
/// UART to choose the console stays silent.  A UART behind PCI is not used:
/// `port::devcons` keeps what is printed until the full console is up.
#[unsafe(no_mangle)]
pub extern "C" fn init_early_uart(dtb_pa: u64) {
    let dt = match unsafe { DeviceTree::from_usize(dtb_pa as usize) } {
        Ok(dt) => dt,
        Err(_) => return,
    };

    let Some((kind, node)) = console::choose(&dt) else {
        return;
    };
    if console::is_behind_pci(&dt, &node) {
        return;
    }
    let Some(range) = dt.node_reg(node, 0) else {
        return;
    };
    let base = range.start.addr() as usize;
    match kind {
        Kind::MiniUart => {
            init_mini_uart(base);
            unsafe { *EARLY_UART.get() = (EarlyUart::MiniUart, base) };
        }
        Kind::Pl011 => unsafe { *EARLY_UART.get() = (EarlyUart::Pl011, base) },
    }
}

/// Write one byte to the chosen early console, or nothing if no console was
/// chosen.
#[unsafe(no_mangle)]
pub extern "C" fn init_early_uart_putc(b: u8) {
    let (kind, base) = early_uart();
    putb(kind, base, b);
}

pub fn putstr(s: &str) {
    for b in s.bytes() {
        init_early_uart_putc(b);
    }
}

/// Print a message on the early UART and halt.  Used for fatal errors before
/// the MMU is on, where the normal panic handler cannot run.
pub fn fatal(msg: &str) -> ! {
    putstr(msg);
    loop {
        unsafe { core::arch::asm!("wfe", options(nostack, preserves_flags)) };
    }
}

pub fn putu64h(v: u64) {
    putstr("0x");
    for i in 0..16 {
        let a = ((v >> ((15 - i) * 4)) & 0xf) as u8;
        if a < 10 {
            init_early_uart_putc(b'0' + a);
        } else {
            init_early_uart_putc(b'a' + a - 10);
        }
    }
}

/// Set up a very early uart - the miniuart.  The full driver is in
/// uartmini.rs.  This code is just enough to help debug the early stage.
/// Only the Pi 4 has this UART, so the AUX enable and GPIO registers are at
/// their fixed Pi 4 addresses; only the UART's own registers follow `base`.
fn init_mini_uart(base: usize) {
    unsafe {
        write_or_volatile(AUX_ENABLES as *mut u32, 1);
        write_volatile((base + MU_CNTL) as *mut u32, 0);
        write_volatile((base + MU_LCR) as *mut u32, 3);
        write_volatile((base + MU_MCR) as *mut u32, 0);
        write_volatile((base + MU_IER) as *mut u32, 0);
        write_volatile((base + MU_IIR) as *mut u32, 0xc6);
        write_volatile((base + MU_BAUD) as *mut u32, crate::uartmini::BAUD_REG);
    }

    // Initialise GPIO pins for minuart
    unsafe {
        // Set up GPIO pin 14 pull up/down state
        // Mask all but bits 28:29
        write_and_volatile(GPIO_PUP_PDN_CNTRL_REG0 as *mut u32, 0xcfffffff);

        // Set GPIO pins 14 to be used for ALT5 - UART1 (miniuart)
        let mut gpfsel1_val = read_volatile(GPFSEL1 as *const u32);
        // Mask all but bits 12:14 (pin 14)
        gpfsel1_val &= 0xffff8fff;
        // Pin 14, ALT5
        gpfsel1_val |= 0x00002000;
        write_volatile(GPFSEL1 as *mut u32, gpfsel1_val);

        // Set up GPIO pin 15 pull up/down state
        // Mask all but bits 30:31
        write_and_volatile(GPIO_PUP_PDN_CNTRL_REG0 as *mut u32, 0x3fffffff);

        // Set GPIO pins 15 to be used for ALT5 - UART1 (miniuart)
        let mut gpfsel1_val = read_volatile(GPFSEL1 as *const u32);
        // Mask all but bits 15:17 (pin 15)
        gpfsel1_val &= 0xfffc7fff;
        // Pin 15, ALT5
        gpfsel1_val |= 0x00010000;
        write_volatile(GPFSEL1 as *mut u32, gpfsel1_val);
    }

    // Enable miniuart
    unsafe {
        write_volatile((base + MU_CNTL) as *mut u32, 3);
    }
}

unsafe fn write_or_volatile<T: BitOrAssign>(dst: *mut T, val: T) {
    unsafe {
        let mut new_val = read_volatile(dst);
        new_val |= val;
        write_volatile(dst, new_val);
    }
}

unsafe fn write_and_volatile<T: BitAndAssign>(dst: *mut T, val: T) {
    unsafe {
        let mut new_val = read_volatile(dst);
        new_val &= val;
        write_volatile(dst, new_val);
    }
}
