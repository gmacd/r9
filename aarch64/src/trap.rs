use core::arch::asm;
use core::fmt;
use core::sync::atomic::{AtomicBool, Ordering};

use crate::gic;
use crate::reg::esr_el1::{EsrEl1, ExceptionClass};
use port::println;

/// Set when the fatal path has been entered: the unhandled-trap branch of
/// [`trap`].  Entered again, it prints one short line and halts instead of
/// printing and faulting again.  A fault raised while the panic handler
/// prints re-enters through the vectors into [`trap`], so the claim in
/// `trap` bounds every re-entry into the fatal path.
static FATAL_ENTERED: AtomicBool = AtomicBool::new(false);

/// Claim the fatal path.  Returns `true` for the first entry into it, and
/// `false` when it has already been entered, so the caller prints one short
/// line and halts instead of printing and faulting again.
pub fn claim_fatal_path() -> bool {
    !FATAL_ENTERED.swap(true, Ordering::Relaxed)
}

/// Halt forever, waiting for an interrupt that never comes.
pub(crate) fn halt() -> ! {
    loop {
        // SAFETY: waits for an interrupt with no side effects beyond waiting.
        unsafe { asm!("wfi", options(nomem, preserves_flags)) };
    }
}

#[cfg(not(test))]
mod entry {
    use core::arch::naked_asm;
    use core::mem::offset_of;

    use super::{EMERGENCY_STACK_TOP, TrapFrame, stack_overflow, trap_unsafe};

    /// The exception vector table for exceptions taken to EL1: 16 entries of
    /// 128 bytes (Arm ARM DDI 0487 M.d, D1.4.1.6).  Each entry makes room for
    /// a `TrapFrame`, tests that SP is still in a kernel stack rather than
    /// in the guard below one, saves x0 and x1, and passes its index to
    /// `trap_entry` in x1.  An entry whose stack has overflowed switches SP
    /// to the emergency stack and calls `stack_overflow`.
    ///
    /// On entry from EL0 the exception is taken on SP_EL1, not on the user
    /// stack: the CPU switches the running stack pointer to SP_EL1 whatever
    /// SP_EL0 held, and SP_EL1 is the kernel stack the context switch left
    /// for the process — a slot of the kernel stack region, whose upper 16
    /// KiB every address has bit 14 in.  The user stack pointer is saved in
    /// the frame's `sp_el0` and restored on the way out, and the test below
    /// reads bit 14 of the kernel stack SP as it does for any entry.
    ///
    /// The test reads bit 14 of SP without a spare register: with S the new
    /// SP and X the old x0, `add sp, sp, x0` leaves SP + X in SP, then
    /// `sub x0, sp, x0` leaves S in x0 for `tbz` to test, and `sub x0, sp,
    /// x0` with `sub sp, sp, x0` undo the pair, restoring x0 to X and SP to
    /// S.  The overflow path may lose x0 and x1, which the panic path
    /// allows.
    #[unsafe(naked)]
    #[rustc_align(2048)]
    pub(super) unsafe extern "C" fn exception_vectors() {
        naked_asm!(
            r#"
        .irp vector, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
        .balign 128
        sub sp, sp, #{frame_size}
        add sp, sp, x0
        sub x0, sp, x0
        tbz x0, #14, .Lstack_overflow
        sub x0, sp, x0
        sub sp, sp, x0
        stp x0, x1, [sp, #{x0}]
        mov x1, #\vector
        b {trap_entry}
        .endr
.Lstack_overflow:
        adrp x0, {emergency_top}
        add x0, x0, :lo12:{emergency_top}
        mov sp, x0
        b {stack_overflow}
        "#,
            frame_size = const size_of::<TrapFrame>(),
            x0 = const offset_of!(TrapFrame, x0),
            emergency_top = sym EMERGENCY_STACK_TOP,
            trap_entry = sym trap_entry,
            stack_overflow = sym stack_overflow,
        );
    }

    /// Save the rest of the `TrapFrame`, call `trap_unsafe`, then restore the
    /// frame and return from the exception.  On entry SP points to the frame,
    /// x0 and x1 are saved in it, and x1 holds the vector index.
    #[unsafe(naked)]
    unsafe extern "C" fn trap_entry() {
        naked_asm!(
            r#"
        stp x2, x3, [sp, #{x2}]
        stp x4, x5, [sp, #{x4}]
        stp x6, x7, [sp, #{x6}]
        stp x8, x9, [sp, #{x8}]
        stp x10, x11, [sp, #{x10}]
        stp x12, x13, [sp, #{x12}]
        stp x14, x15, [sp, #{x14}]
        stp x16, x17, [sp, #{x16}]
        stp x18, x19, [sp, #{x18}]
        stp x20, x21, [sp, #{x20}]
        stp x22, x23, [sp, #{x22}]
        stp x24, x25, [sp, #{x24}]
        stp x26, x27, [sp, #{x26}]
        stp x28, x29, [sp, #{x28}]

        // x30, and SP as it was when the exception was taken
        add x0, sp, #{frame_size}
        stp x30, x0, [sp, #{x30}]

        mrs x2, sp_el0
        mrs x3, tpidr_el0
        stp x2, x3, [sp, #{sp_el0}]

        mrs x2, elr_el1
        mrs x3, spsr_el1
        stp x2, x3, [sp, #{elr_el1}]
        mrs x2, esr_el1
        mrs x3, far_el1
        stp x2, x3, [sp, #{esr_el1}]

        // trap_unsafe(frame, vector)
        mov x0, sp
        bl {trap_unsafe}

        ldp x2, x3, [sp, #{elr_el1}]
        msr elr_el1, x2
        msr spsr_el1, x3

        ldp x2, x3, [sp, #{sp_el0}]
        msr sp_el0, x2
        msr tpidr_el0, x3

        ldp x0, x1, [sp, #{x0}]
        ldp x2, x3, [sp, #{x2}]
        ldp x4, x5, [sp, #{x4}]
        ldp x6, x7, [sp, #{x6}]
        ldp x8, x9, [sp, #{x8}]
        ldp x10, x11, [sp, #{x10}]
        ldp x12, x13, [sp, #{x12}]
        ldp x14, x15, [sp, #{x14}]
        ldp x16, x17, [sp, #{x16}]
        ldp x18, x19, [sp, #{x18}]
        ldp x20, x21, [sp, #{x20}]
        ldp x22, x23, [sp, #{x22}]
        ldp x24, x25, [sp, #{x24}]
        ldp x26, x27, [sp, #{x26}]
        ldp x28, x29, [sp, #{x28}]
        ldr x30, [sp, #{x30}]
        add sp, sp, #{frame_size}

        eret
        "#,
            frame_size = const size_of::<TrapFrame>(),
            x0 = const offset_of!(TrapFrame, x0),
            x2 = const offset_of!(TrapFrame, x2),
            x4 = const offset_of!(TrapFrame, x4),
            x6 = const offset_of!(TrapFrame, x6),
            x8 = const offset_of!(TrapFrame, x8),
            x10 = const offset_of!(TrapFrame, x10),
            x12 = const offset_of!(TrapFrame, x12),
            x14 = const offset_of!(TrapFrame, x14),
            x16 = const offset_of!(TrapFrame, x16),
            x18 = const offset_of!(TrapFrame, x18),
            x20 = const offset_of!(TrapFrame, x20),
            x22 = const offset_of!(TrapFrame, x22),
            x24 = const offset_of!(TrapFrame, x24),
            x26 = const offset_of!(TrapFrame, x26),
            x28 = const offset_of!(TrapFrame, x28),
            x30 = const offset_of!(TrapFrame, x30),
            sp_el0 = const offset_of!(TrapFrame, sp_el0),
            elr_el1 = const offset_of!(TrapFrame, elr_el1),
            esr_el1 = const offset_of!(TrapFrame, esr_el1),
            trap_unsafe = sym trap_unsafe,
        );
    }
}

#[cfg(not(test))]
core::arch::global_asm!(
    r#"
    .pushsection .bss.emergency,"aw",@nobits
    .balign 32768
    .space 32768
    .global EMERGENCY_STACK_TOP
    EMERGENCY_STACK_TOP:
    .popsection
    "#
);

#[cfg(not(test))]
unsafe extern "C" {
    /// The top of the emergency stack, defined by the `global_asm!` above.
    static EMERGENCY_STACK_TOP: u8;
}

/// Called from the exception vector entry when the entry test finds SP out
/// of a kernel stack: SP has been switched to the emergency stack, and this
/// panics with a message that names the overflow.  The panic handler prints
/// it and halts.
///
/// The emergency stack is 32 KiB of `.bss` aligned to 32 KiB, so bit 14 of
/// every address in its upper 16 KiB is 1, like a kernel stack, and the
/// entry test passes for exceptions taken on it.  Its lower 16 KiB is never
/// used, so a panic path that outgrows the stack corrupts only this slack.
#[cfg(not(test))]
fn stack_overflow() -> ! {
    panic!("kernel stack overflow")
}

/// IRQ mask bit in DAIF.
#[cfg(not(test))]
const DAIF_I: u64 = 1 << 7;

pub fn init() {
    #[cfg(not(test))]
    unsafe {
        // Set up a vector table for any exception that is taken to EL1, but don't unmask interrupts
        asm!(
            "adr {tmp}, {vectors}",
            "msr vbar_el1, {tmp}",
            "isb",
            tmp = out(reg) _,
            vectors = sym entry::exception_vectors,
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
    x29: u64, // Frame pointer
    x30: u64, // Link register
    sp: u64,  // SP_EL1 when the exception was taken
    sp_el0: u64,
    tpidr_el0: u64,
    elr_el1: u64,  // Written back on return
    spsr_el1: u64, // Written back on return
    esr_el1: EsrEl1,
    far_el1: u64,
}

impl TrapFrame {
    /// FAR_EL1 is UNKNOWN except for these exceptions (Arm ARM DDI 0487 M.d,
    /// D1.4.2.1).
    fn far_valid(&self) -> bool {
        matches!(
            self.esr_el1.exception_class_enum(),
            Ok(ExceptionClass::InstructionAbortLowerEl
                | ExceptionClass::InstructionAbortSameEl
                | ExceptionClass::PcAlignmentFault
                | ExceptionClass::DataAbortLowerEl
                | ExceptionClass::DataAbortSameEl
                | ExceptionClass::WatchpointLowerEl
                | ExceptionClass::WatchpointSameEl)
        )
    }
}

impl fmt::Debug for TrapFrame {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut s = f.debug_struct("TrapFrame");
        s.field("x0", &format_args!("{:#018x}", self.x0))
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
            .field("x29", &format_args!("{:#018x}", self.x29))
            .field("x30", &format_args!("{:#018x}", self.x30))
            .field("sp", &format_args!("{:#018x}", self.sp))
            .field("sp_el0", &format_args!("{:#018x}", self.sp_el0))
            .field("tpidr_el0", &format_args!("{:#018x}", self.tpidr_el0))
            .field("elr_el1", &format_args!("{:#018x}", self.elr_el1))
            .field("spsr_el1", &format_args!("{:#018x}", self.spsr_el1))
            .field("esr_el1", &format_args!("{:#?}", self.esr_el1));
        if self.far_valid() {
            s.field("far_el1", &format_args!("{:#018x}", self.far_el1));
        }
        s.finish()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn trap_unsafe(frame: *mut TrapFrame, vector: u64) {
    unsafe { trap(frame.as_mut().unwrap(), vector) }
}

/// Index in the vector table of an IRQ from EL1 with SP_EL1.
const VECTOR_EL1_IRQ: usize = 5;

/// Index in the vector table of an IRQ from EL0.
const VECTOR_EL0_IRQ: usize = 9;

/// The source index of a vector taken from EL0: vectors 8 to 11.
const VECTOR_SOURCE_EL0: usize = 2;

/// The exception class number of an `svc` taken from AArch64.  The
/// [`ExceptionClass`] enum has no variant for it, so
/// [`EsrEl1::exception_class_enum`] reports it as the error number 21.
const EC_SVC: u8 = 21;

/// The fault status code of an instruction or data abort: the low six bits
/// of the ISS.
const ABORT_STATUS: u32 = 0x3f;

/// A fixed buffer that [`core::fmt`] writes into, truncating at the end of
/// the buffer, so a short string can be formatted without allocating.
struct ReasonWriter<'a> {
    bytes: &'a mut [u8],
    len: usize,
}

impl core::fmt::Write for ReasonWriter<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let bytes = s.as_bytes();
        let n = bytes.len().min(self.bytes.len() - self.len);
        self.bytes[self.len..self.len + n].copy_from_slice(&bytes[..n]);
        self.len += n;
        Ok(())
    }
}

/// The short reason the running user process died from the exception in
/// `frame`: an abort names the faulting address, the instruction that took
/// it and the fault status code, and any other exception from user mode
/// gets a short form of what it was.  An `svc` never reaches this: the trap
/// path runs it through the syscall dispatch first.  The reason is copied
/// into a [`DeathReason`](port::proc::DeathReason)'s fixed buffer.
fn user_death_reason(frame: &TrapFrame) -> port::proc::DeathReason {
    use core::fmt::Write as _;
    let mut buf = [0u8; port::proc::DEATH_REASON_LEN];
    let (far, pc) = (frame.far_el1, frame.elr_el1);
    let status = frame.esr_el1.iss() & ABORT_STATUS;
    let len = {
        let mut writer = ReasonWriter { bytes: &mut buf, len: 0 };
        match frame.esr_el1.exception_class_enum() {
            Ok(ExceptionClass::DataAbortLowerEl) => {
                let _ =
                    write!(writer, "fault: data abort at {far:#x} pc {pc:#x} status {status:#x}");
            }
            Ok(ExceptionClass::InstructionAbortLowerEl) => {
                let _ = write!(
                    writer,
                    "fault: instruction abort at {far:#x} pc {pc:#x} status {status:#x}"
                );
            }
            Ok(class) => {
                let _ = write!(writer, "fault: {class:?}");
            }
            Err(number) => {
                let _ = write!(writer, "fault: exception class {number:#x}");
            }
        }
        writer.len
    };
    port::proc::DeathReason::from_bytes(&buf[..len])
}

/// Dispatch one exception taken to EL1 by its vector.  An IRQ goes to the
/// GIC handler, an `svc` from EL0 goes to the syscall dispatch with the
/// number and arguments from the frame and the result written back to x0,
/// and any other synchronous exception from EL0 ends the process with a
/// short reason.  An FIQ or SError taken from EL0 is a kernel fault, taken
/// as it is from EL1: an SError is asynchronous and need not belong to the
/// process that was running, and the kernel never enables FIQ, so both stop
/// the kernel on the fatal path below, as they do from EL1.
fn trap(frame: &mut TrapFrame, vector: u64) {
    const SOURCES: [&str; 4] = ["EL1 with SP_EL0", "EL1", "EL0", "EL0 (AArch32)"];
    const KINDS: [&str; 4] = ["synchronous exception", "IRQ", "FIQ", "SError"];
    let vector = vector as usize;
    let from_el0 = vector / 4 == VECTOR_SOURCE_EL0;

    if vector == VECTOR_EL1_IRQ || vector == VECTOR_EL0_IRQ {
        gic::irq();
        if from_el0 && port::proc::dying() {
            port::proc::user_died(port::proc::DeathReason::from_bytes(b"killed"));
        }
        port::proc::preempt_check();
        return;
    }

    if from_el0 && vector % 4 == 0 {
        if frame.esr_el1.exception_class_enum() == Err(EC_SVC) {
            let result = port::syscall::dispatch(
                frame.x8,
                [frame.x0, frame.x1, frame.x2, frame.x3, frame.x4, frame.x5],
            );
            frame.x0 = result;
            return;
        }
        port::proc::user_died(user_death_reason(frame));
    }

    if !claim_fatal_path() {
        println!("fatal path re-entered");
        halt();
    }

    println!("{:#?}", frame);
    panic!("Unhandled {} from {}", KINDS[vector % 4], SOURCES[(vector / 4) % 4]);
}

/// Unmask IRQs.
pub fn spllo() {
    // SAFETY: clears this CPU's IRQ mask bit in DAIF.
    unsafe { asm!("msr DAIFClr, #2", options(nomem, nostack, preserves_flags)) };
}

#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_splhi() -> bool {
    let daif: u64;
    // SAFETY: reads DAIF and sets its IRQ mask bit, touching nothing else.
    unsafe {
        asm!("mrs {daif}, daif", daif = out(reg) daif, options(nomem, nostack, preserves_flags));
        asm!("msr DAIFSet, #2", options(nomem, nostack, preserves_flags));
    }
    daif & DAIF_I == 0
}

#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_splx(enabled: bool) {
    // SAFETY: sets or clears this CPU's IRQ mask bit in DAIF.
    unsafe {
        if enabled {
            asm!("msr DAIFClr, #2", options(nomem, nostack, preserves_flags));
        } else {
            asm!("msr DAIFSet, #2", options(nomem, nostack, preserves_flags));
        }
    }
}

#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_islo() -> bool {
    let daif: u64;
    // SAFETY: reads DAIF, touching nothing else.
    unsafe {
        asm!("mrs {daif}, daif", daif = out(reg) daif, options(nomem, nostack, preserves_flags))
    };
    daif & DAIF_I == 0
}

/// Point TPIDR_EL1 at this CPU's [`Mach`](port::mach::Mach), once, during
/// boot.  The vector code does not touch TPIDR_EL1, so nothing depends on it
/// before this runs, and [`arch_cpu_id`] reads it from here on.
pub fn init_cpu() {
    #[cfg(not(test))]
    unsafe {
        // SAFETY: writes TPIDR_EL1, touching nothing else.
        asm!("msr tpidr_el1, {}", in(reg) port::mach::base(), options(nomem, nostack, preserves_flags));
    }
}

#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_cpu_id() -> usize {
    let tpidr: usize;
    // SAFETY: reads TPIDR_EL1, touching nothing else.
    unsafe {
        asm!("mrs {tpidr}, tpidr_el1", tpidr = out(reg) tpidr, options(nomem, nostack, preserves_flags))
    };
    tpidr.wrapping_sub(port::mach::base()) / core::mem::size_of::<port::mach::Mach>()
}

/// Drop into user mode at `entry` with stack pointer `sp`: SP_EL0,
/// TPIDR_EL0, ELR_EL1 and SPSR_EL1 are set, the general registers are
/// zeroed, and `eret` lands in user mode with interrupts unmasked.
/// Interrupts are masked first and stay masked until the `eret`: taking one
/// overwrites ELR_EL1 and SPSR_EL1, and the `eret` would then go to the
/// kernel address the interrupt returned to.  This never returns: the
/// process's next run enters here again, and the first return to user mode
/// leaves the kernel for good.
#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_enter_user(entry: usize, sp: usize) {
    // SAFETY: the machine operations are register writes and `eret` to the
    // caller's target.  `entry` and `sp` are consumed into ELR_EL1 and
    // SP_EL0 before the general registers are zeroed, so clearing them is
    // safe, no interrupt can overwrite ELR_EL1 or SPSR_EL1 before the `eret`
    // uses them, and SPSR_EL1's EL0t mode leaves interrupts unmasked.
    unsafe {
        asm!(
            "msr DAIFSet, #2",
            "msr sp_el0, {sp}",
            "msr elr_el1, {entry}",
            "mov x0, xzr",
            "mov x1, xzr",
            "mov x2, xzr",
            "mov x3, xzr",
            "mov x4, xzr",
            "mov x5, xzr",
            "mov x6, xzr",
            "mov x7, xzr",
            "mov x8, xzr",
            "mov x9, xzr",
            "mov x10, xzr",
            "mov x11, xzr",
            "mov x12, xzr",
            "mov x13, xzr",
            "mov x14, xzr",
            "mov x15, xzr",
            "mov x16, xzr",
            "mov x17, xzr",
            "mov x18, xzr",
            "mov x19, xzr",
            "mov x20, xzr",
            "mov x21, xzr",
            "mov x22, xzr",
            "mov x23, xzr",
            "mov x24, xzr",
            "mov x25, xzr",
            "mov x26, xzr",
            "mov x27, xzr",
            "mov x28, xzr",
            "mov x29, xzr",
            "mov x30, xzr",
            "msr tpidr_el0, xzr",
            "msr spsr_el1, xzr",
            "eret",
            sp = in(reg) sp,
            entry = in(reg) entry,
            options(noreturn),
        );
    }
}

#[cfg(test)]
std::thread_local! {
    static TEST_MASKED: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_splhi() -> bool {
    TEST_MASKED.with(|masked| !masked.replace(true))
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_splx(enabled: bool) {
    TEST_MASKED.with(|masked| masked.set(!enabled));
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_islo() -> bool {
    TEST_MASKED.with(|masked| !masked.get())
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_cpu_id() -> usize {
    0
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_enter_user(_entry: usize, _sp: usize) {}
