use core::arch::asm;
use core::fmt;

use crate::reg::esr_el1::EsrEl1;
use port::println;

#[cfg(not(test))]
core::arch::global_asm!(include_str!("trap.S"));

/// IRQ mask bit in DAIF.
const DAIF_I: u64 = 1 << 7;

pub fn init() {
    #[cfg(not(test))]
    unsafe {
        // Set up a vector table for any exception that is taken to EL1, then enable IRQ
        asm!(
            "adr {tmp}, exception_vectors",
            "msr vbar_el1, {tmp}",
            "msr DAIFClr, #2",
            tmp = out(reg) _,
        );
    }
}

/// Register frame at time interrupt was taken
#[repr(C, align(16))]
pub struct TrapFrame {
    x0: u64,
    x1: u64,
    x2: u64,
    x3: u64,
    x4: u64,
    x5: u64,
    x6: u64,
    x7: u64,
    x8: u64,
    x9: u64,
    x10: u64,
    x11: u64,
    x12: u64,
    x13: u64,
    x14: u64,
    x15: u64,
    x16: u64,
    x17: u64,
    x18: u64,
    x19: u64,
    x20: u64,
    x21: u64,
    x22: u64,
    x23: u64,
    x24: u64,
    x25: u64,
    x26: u64,
    x27: u64,
    x28: u64,
    frame_pointer: u64, // x29
    link_register: u64, // x30
    esr_el1: EsrEl1,
    elr_el1: u64,
    far_el1: u64,
    interrupt_type: u64,
}

impl fmt::Debug for TrapFrame {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TrapFrame")
            .field("x0", &format_args!("{:#018x}", self.x0))
            .field("x1", &format_args!("{:#018x}", self.x1))
            .field("x2", &format_args!("{:#018x}", self.x2))
            .field("x3", &format_args!("{:#018x}", self.x3))
            .field("x4", &format_args!("{:#018x}", self.x4))
            .field("x5", &format_args!("{:#018x}", self.x5))
            .field("x6", &format_args!("{:#018x}", self.x6))
            .field("x7", &format_args!("{:#018x}", self.x7))
            .field("x8", &format_args!("{:#018x}", self.x8))
            .field("x9", &format_args!("{:#018x}", self.x9))
            .field("x10", &format_args!("{:#018x}", self.x10))
            .field("x11", &format_args!("{:#018x}", self.x11))
            .field("x12", &format_args!("{:#018x}", self.x12))
            .field("x13", &format_args!("{:#018x}", self.x13))
            .field("x14", &format_args!("{:#018x}", self.x14))
            .field("x15", &format_args!("{:#018x}", self.x15))
            .field("x16", &format_args!("{:#018x}", self.x16))
            .field("x17", &format_args!("{:#018x}", self.x17))
            .field("x18", &format_args!("{:#018x}", self.x18))
            .field("x19", &format_args!("{:#018x}", self.x19))
            .field("x20", &format_args!("{:#018x}", self.x20))
            .field("x21", &format_args!("{:#018x}", self.x21))
            .field("x22", &format_args!("{:#018x}", self.x22))
            .field("x23", &format_args!("{:#018x}", self.x23))
            .field("x24", &format_args!("{:#018x}", self.x24))
            .field("x25", &format_args!("{:#018x}", self.x25))
            .field("x26", &format_args!("{:#018x}", self.x26))
            .field("x27", &format_args!("{:#018x}", self.x27))
            .field("x28", &format_args!("{:#018x}", self.x28))
            .field("x29 (frame_pointer)", &format_args!("{:#018x}", self.frame_pointer))
            .field("x30 (link_register)", &format_args!("{:#018x}", self.link_register))
            .field("esr_el1", &format_args!("{:#?}", self.esr_el1))
            .field("elr_el1", &format_args!("{:#018?}", self.elr_el1))
            .field("far_el1", &format_args!("{:#018?}", self.far_el1))
            .field("interrupt_type", &format_args!("{}", self.interrupt_type))
            .finish()
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn trap_unsafe(frame: *mut TrapFrame) {
    unsafe { trap(frame.as_mut().unwrap()) }
}

fn trap(frame: &mut TrapFrame) {
    if frame.esr_el1.ec() == 0x15 {
        // Syscall
        let syscallid = frame.esr_el1.iss();
        println!("Syscall {syscallid}");
    } else {
        println!("{:#?}", frame);
        println!("Unhandled interrupt");
    }

    loop {
        core::hint::spin_loop();
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum IntrStatus {
    Disabled,
    Enabled,
}

/// Returns true if IRQs are enabled.
pub fn islo() -> bool {
    let daif: u64;
    unsafe {
        asm!("mrs {daif}, daif", daif = out(reg) daif, options(nomem, nostack, preserves_flags))
    };
    daif & DAIF_I == 0
}

/// Enable IRQs, returning the previous status.
pub fn spllo() -> IntrStatus {
    let prev = intrstatus();
    unsafe { asm!("msr DAIFClr, #2", options(nomem, nostack, preserves_flags)) };
    prev
}

/// Disable IRQs, returning the previous status.
pub fn splhi() -> IntrStatus {
    let prev = intrstatus();
    unsafe { asm!("msr DAIFSet, #2", options(nomem, nostack, preserves_flags)) };
    prev
}

/// Set the IRQ status to `x`, returning the previous status.
pub fn splx(x: IntrStatus) -> IntrStatus {
    match x {
        IntrStatus::Disabled => splhi(),
        IntrStatus::Enabled => spllo(),
    }
}

fn intrstatus() -> IntrStatus {
    if islo() { IntrStatus::Enabled } else { IntrStatus::Disabled }
}
