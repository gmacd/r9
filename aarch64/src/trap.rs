use core::arch::asm;
#[cfg(not(test))]
use core::cell::SyncUnsafeCell;
use core::fmt;
use core::mem::offset_of;

use crate::reg::esr_el1::{EsrEl1, ExceptionClass};
use crate::stack::Place;
#[cfg(not(test))]
use crate::usercopy;
use crate::{fatal, gic};
use port::arch::Owned;
#[cfg(not(test))]
use port::lock::IrqLock;
use port::mach::MAX_CPUS;

/// A stack for the panic of a CPU whose kernel stack has overflowed.
///
/// It is 32 KiB aligned to 32 KiB, so bit 14 of every address in its upper
/// 16 KiB is 1, like a kernel stack, and the entry test passes for exceptions
/// taken on it.  Its lower 16 KiB is never used, so a panic path that outgrows
/// the stack corrupts only this slack, and one that faults in it starts again
/// at the top.
#[cfg(not(test))]
#[repr(align(32768))]
struct EmergencyStack {
    _bytes: [u8; EMERGENCY_STACK_SIZE],
}

#[cfg(not(test))]
const EMERGENCY_STACK_SIZE: usize = 32 * 1024;

/// The emergency stack of each CPU, by number.
#[cfg(not(test))]
static EMERGENCY_STACKS: SyncUnsafeCell<[EmergencyStack; MAX_CPUS]> =
    SyncUnsafeCell::new([const { EmergencyStack { _bytes: [0; EMERGENCY_STACK_SIZE] } }; MAX_CPUS]);

#[cfg(not(test))]
mod entry {
    use core::arch::naked_asm;
    use core::mem::offset_of;

    use port::mach::Mach;

    use super::{
        EMERGENCY_STACK_SIZE, EMERGENCY_STACKS, RECORD, TrapFrame, stack_overflow, trap_unsafe,
    };

    /// The exception vector table for exceptions taken to EL1: 16 entries of
    /// 128 bytes (Arm ARM DDI 0487 M.d, D1.4.1.6).  Each entry makes room for
    /// a `TrapFrame`, tests that SP is still in a kernel stack rather than
    /// in the guard below one, saves x0 and x1, and passes its index to
    /// `trap_entry` in x1.  An entry whose stack has overflowed switches SP
    /// to this CPU's emergency stack and calls `stack_overflow`.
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
    /// S.  The overflow path never returns, so it may use x0 and x1.  It finds the number of
    /// the CPU through TPIDR_EL1, which `init_cpu` sets before the CPU has these vectors.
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
        mrs x0, tpidr_el1
        ldr x0, [x0, #{cpu}]
        add x0, x0, #1
        adrp x1, {stacks}
        add x1, x1, :lo12:{stacks}
        add x0, x1, x0, lsl #{stack_shift}
        mov sp, x0
        mov x0, x29
        mov x1, x30
        b {stack_overflow}
        "#,
            frame_size = const size_of::<TrapFrame>(),
            x0 = const offset_of!(TrapFrame, x0),
            cpu = const offset_of!(Mach, cpu),
            stacks = sym EMERGENCY_STACKS,
            stack_shift = const EMERGENCY_STACK_SIZE.ilog2(),
            trap_entry = sym trap_entry,
            stack_overflow = sym stack_overflow,
        );
    }

    /// Save the rest of the `TrapFrame`, call `trap_unsafe`, then restore the
    /// frame and return from the exception.  On entry SP points to the frame,
    /// x0 and x1 are saved in it, and x1 holds the vector index.
    #[unsafe(naked)]
    pub(super) unsafe extern "C" fn trap_entry() {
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

        // trap_unsafe(frame, vector), and x29 and x30 in the frame are a frame record
        mov x0, sp
        add x29, sp, #{x29}
        bl {trap_unsafe}
    1:
        .pushsection .rodata.trap_return, "a"
        .balign 8
        .globl trap_return
    trap_return:
        .quad 1b
        .popsection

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
            x29 = const RECORD,
            x30 = const offset_of!(TrapFrame, x30),
            sp_el0 = const offset_of!(TrapFrame, sp_el0),
            elr_el1 = const offset_of!(TrapFrame, elr_el1),
            esr_el1 = const offset_of!(TrapFrame, esr_el1),
            trap_unsafe = sym trap_unsafe,
        );
    }
}

/// Called from the exception vector entry when the entry test finds SP out
/// of a kernel stack: SP has been switched to this CPU's [`EmergencyStack`], and this
/// ends the kernel with a message that names the overflow and the stack that did, whose x29 and x30
/// these are.
#[cfg(not(test))]
extern "C" fn stack_overflow(fp: u64, lr: u64) -> ! {
    let pc: u64;
    // SAFETY: this reads where the exception came from.
    unsafe { asm!("mrs {}, elr_el1", out(reg) pc, options(nomem, nostack, preserves_flags)) };
    fatal::die(format_args!("panic: kernel stack overflow\n"), Some(Place { pc, lr, fp }))
}

/// Where the addresses of the emergency stacks are.
#[cfg(not(test))]
pub fn emergency_stacks() -> core::ops::Range<usize> {
    let start = EMERGENCY_STACKS.get().addr();
    start..start + MAX_CPUS * EMERGENCY_STACK_SIZE
}

/// Where the record of what was interrupted is in a [`TrapFrame`]: its x29 and x30.
const RECORD: usize = offset_of!(TrapFrame, x29);
const _: () = assert!(offset_of!(TrapFrame, x30) == RECORD + 8);

#[cfg(not(test))]
unsafe extern "C" {
    /// The address behind the call in `trap_entry`, which puts it here.
    safe static trap_return: u64;
}

/// Whether `address` is where [`trap_unsafe`] returns to.
#[cfg(not(test))]
pub fn is_from_trap(address: u64) -> bool {
    address == trap_return
}

/// Where the kernel was when it took an exception, or `None` if a program did.  `read` reads a word
/// of the [`TrapFrame`], by how far it is from the frame's record.
#[cfg(not(test))]
pub fn interrupted(read: impl Fn(i64) -> Option<u64>) -> Option<Place> {
    let read = |offset: usize| read(offset as i64 - RECORD as i64);
    let is_kernel = read(offset_of!(TrapFrame, spsr_el1))? & SPSR_MODE != 0;
    let [pc, lr, fp] = [
        read(offset_of!(TrapFrame, elr_el1))?,
        read(offset_of!(TrapFrame, x30))?,
        read(offset_of!(TrapFrame, x29))?,
    ];
    is_kernel.then_some(Place { pc, lr, fp })
}

/// The bits of SPSR_EL1 that are 0 for an exception from user mode in AArch64.
#[cfg(not(test))]
const SPSR_MODE: u64 = 0x1f;

/// IRQ mask bit in DAIF.
#[cfg(not(test))]
const DAIF_I: u64 = 1 << 7;

/// Register frame at time interrupt was taken
#[derive(Clone, Copy)]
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

/// Index in the vector table of a synchronous exception from EL1 with SP_EL1.
#[cfg(not(test))]
const VECTOR_EL1_SYNC: usize = 4;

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

/// The fault status code of a permission fault at level 3, where the user pages are mapped.
const PERMISSION_FAULT_LEVEL3: u32 = 0xf;

/// The WnR bit of the ISS of a data abort: the access was a write.  An instruction that reads
/// and writes has it unless the read alone would have faulted.
const ABORT_WRITE: u32 = 1 << 6;

/// The fault status codes of a translation fault, at any level.
const TRANSLATION_FAULTS: core::ops::RangeInclusive<u32> = 0x4..=0x7;

/// An access by a program that may be right when it is made again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Access {
    /// A write, to a page that it may only read or where none is.
    Write,
    /// A read, or the fetch of an instruction, where no page is.
    Read,
}

/// The access that `esr` is of, or `None` for any other exception (Arm ARM DDI 0487, the ISS
/// encodings for an exception from a Data Abort and from an Instruction Abort).
fn access(esr: &EsrEl1) -> Option<Access> {
    let status = esr.iss() & ABORT_STATUS;
    let is_missing = TRANSLATION_FAULTS.contains(&status);
    match esr.exception_class_enum() {
        Ok(ExceptionClass::DataAbortLowerEl) if esr.iss() & ABORT_WRITE != 0 => {
            (is_missing || status == PERMISSION_FAULT_LEVEL3).then_some(Access::Write)
        }
        Ok(ExceptionClass::DataAbortLowerEl | ExceptionClass::InstructionAbortLowerEl) => {
            is_missing.then_some(Access::Read)
        }
        _ => None,
    }
}

/// Whether the program can make again the access that `frame` is of.  A neighbour in the same space
/// may have it that a page isn't there for a moment, so this looks again, for a write with
/// `own_page` and for a read with `is_user_page`.
fn look_again(
    frame: &TrapFrame,
    own_page: impl FnOnce(usize) -> Owned,
    is_user_page: impl FnOnce(usize) -> bool,
) -> Owned {
    let addr = frame.far_el1 as usize;
    match access(&frame.esr_el1) {
        Some(Access::Write) => own_page(addr),
        Some(Access::Read) if is_user_page(addr) => Owned::Yes,
        _ => Owned::NotWritable,
    }
}

/// Have a copy of user memory that took the exception in `frame` return, with the address of the fault
/// in x1.  Returns whether it was one.
#[cfg(not(test))]
fn end_user_copy(frame: &mut TrapFrame) -> bool {
    let is_abort = frame.esr_el1.exception_class_enum() == Ok(ExceptionClass::DataAbortSameEl);
    let resumed = usercopy::resume(frame.elr_el1, frame.esr_el1.iss() & ABORT_STATUS);
    let Some(pc) = resumed.filter(|_| is_abort) else {
        return false;
    };
    (frame.elr_el1, frame.x1) = (pc, frame.far_el1);
    true
}

/// The number in the instruction, in the ISS of a `brk` (Arm's System Registers for A-profile,
/// 2026-03, ESR_EL1, "ISS encoding for an exception from execution of a Breakpoint instruction",
/// the field Comment).
const BRK_COMMENT: u32 = 0xffff;

/// Whether the exception is a `brk` with the number of a panic.
fn is_panic(esr: &EsrEl1) -> bool {
    esr.iss() & BRK_COMMENT == port::proc::PANIC_TRAP.into()
}

/// Whether the running user process goes on after the exception that `esr` describes, since it is
/// a breakpoint that a debugger waits for.
fn is_stop(esr: &EsrEl1) -> bool {
    esr.exception_class_enum() == Ok(ExceptionClass::Brk)
        && !is_panic(esr)
        && port::proc::stop_at_breakpoint()
}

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
/// gets a short form of what it was.  A `brk` is `panic` with the number that says so, and
/// `breakpoint` with any other.  An `svc` never reaches this: the trap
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
            Ok(ExceptionClass::Brk) => {
                let why = if is_panic(&frame.esr_el1) { "panic" } else { "breakpoint" };
                let _ = writer.write_str(why);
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

/// The reason the running user process died when there was no memory for the copy of a page
/// that the write in `frame` needs.
fn no_memory_reason(frame: &TrapFrame) -> port::proc::DeathReason {
    use core::fmt::Write as _;
    let mut buf = [0u8; port::proc::DEATH_REASON_LEN];
    let mut writer = ReasonWriter { bytes: &mut buf, len: 0 };
    let (far, pc) = (frame.far_el1, frame.elr_el1);
    let _ = write!(writer, "fault: out of memory for a write at {far:#x} pc {pc:#x}");
    let len = writer.len;
    port::proc::DeathReason::from_bytes(&buf[..len])
}

/// The reason the running user process ends with after the exception in `frame`, when `owned`
/// says what became of the page it was to write, or `None` when it can make the write again.
fn end_after_fault(frame: &TrapFrame, owned: Owned) -> Option<port::proc::DeathReason> {
    match owned {
        Owned::Yes => None,
        Owned::NotWritable => Some(user_death_reason(frame)),
        Owned::NoMemory => Some(no_memory_reason(frame)),
    }
}

/// Dispatch one exception taken to EL1 by its vector, having counted the time the program ran if
/// it was in user mode.  An IRQ stops this CPU if another
/// has panicked, before anything that takes a lock, and else goes to the
/// GIC handler, an `svc` from EL0 goes to the syscall dispatch with the
/// number and arguments from the frame and the frame itself as its handle —
/// the handle a call that makes a child of the running process builds the
/// child's saved state from — and the result written back to x0, an access
/// from EL0 is made again when it can be, as [`look_again`] says, which copies the page first if it
/// has to, with interrupts masked unless memory is short, a `brk`
/// that a debugger waits for stops the process, as does the end of a step, and any other
/// synchronous exception from EL0 ends the process with a short reason.  An IRQ from EL0 that finds
/// the process killed ends it after the preemption check, so a process killed while it was switched
/// out there ends as soon as it runs again.  An `svc` from EL0 runs its dispatch with interrupts
/// enabled, masked again before the frame is restored, so a long call does not block the tick and
/// an interrupt taken in the call nests on the stack below the frame.  A process that
/// is traced stops before it, in [`port::proc::call`].  One that is killed during the
/// call ends at this return, once the call has released what it holds.  Notes are delivered at all
/// these returns, which may change the frame to enter a handler.  An `svc` whose dispatch comes
/// back returns through the frame's link, already the instruction after the `svc`, as the exception
/// saved it when it was taken: the `exits` call and an unknown number end the process before the
/// dispatch comes back, so every call that reaches the return is one that returns.  An FIQ or
/// SError taken from EL0 is a kernel fault, taken as it is from EL1: an SError is asynchronous and
/// need not belong to the process that was running, and the kernel never enables FIQ, so both stop
/// the kernel on the fatal path below, as they do from EL1.  So does a synchronous exception from
/// EL1, but for a fault of a [copy of user memory](crate::usercopy), which returns.
fn trap(frame: &mut TrapFrame, vector: u64) {
    const SOURCES: [&str; 4] = ["EL1 with SP_EL0", "EL1", "EL0", "EL0 (AArch32)"];
    const KINDS: [&str; 4] = ["synchronous exception", "IRQ", "FIQ", "SError"];
    let vector = vector as usize;
    let from_el0 = vector / 4 == VECTOR_SOURCE_EL0;
    if from_el0 {
        end_step();
        port::proc::enter_kernel();
    }

    if vector == VECTOR_EL1_IRQ || vector == VECTOR_EL0_IRQ {
        fatal::stop_after_panic();
        gic::irq();
        port::proc::preempt_check();
        if from_el0 {
            port::proc::note::before_user(Some(&raw mut *frame as usize));
        }
        return;
    }

    if from_el0 && vector % 4 == 0 {
        if frame.esr_el1.exception_class_enum() == Err(EC_SVC) {
            let args = [frame.x0, frame.x1, frame.x2, frame.x3, frame.x4, frame.x5];
            let (number, pc) = (frame.x8, frame.elr_el1);
            let call = || port::proc::Call::new(number, args, pc);
            let result = port::proc::call(call, || {
                spllo();
                let result = port::syscall::dispatch(number, args, &raw mut *frame as usize);
                port::arch::splhi();
                result
            });
            frame.x0 = result;
            port::proc::note::before_user(Some(&raw mut *frame as usize));
            return;
        }
        if frame.esr_el1.exception_class_enum() == Ok(ExceptionClass::SoftwareStepLowerEl) {
            port::proc::stop_after_step();
            port::proc::note::before_user(Some(&raw mut *frame as usize));
            return;
        }
        let owned = look_again(frame, port::proc::own_page, port::arch::is_user_page);
        if let Some(reason) = end_after_fault(frame, owned)
            && !is_stop(&frame.esr_el1)
        {
            port::proc::user_faulted(reason, &raw mut *frame as usize);
        }
        port::proc::note::before_user(Some(&raw mut *frame as usize));
        return;
    }

    #[cfg(not(test))]
    if vector == VECTOR_EL1_SYNC && end_user_copy(frame) {
        return;
    }

    let (kind, source) = (KINDS[vector % 4], SOURCES[(vector / 4) % 4]);
    let place = Place { pc: frame.elr_el1, lr: frame.x30, fp: frame.x29 };
    let place = (!from_el0).then_some(place);
    fatal::die(format_args!("{frame:#?}\npanic: Unhandled {kind} from {source}\n"), place);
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

/// Make this CPU the one numbered `cpu`, the first thing it does in Rust with the MMU on: point
/// TPIDR_EL1 at its [`Mach`](port::mach::Mach), where [`arch_cpu_id`] and the vectors find the
/// number, and then take exceptions through the vectors.  Interrupts stay masked.  The OS lock,
/// which a cold reset sets, is cleared, since no step traps with it.
///
/// Both registers hold any value after a reset (Arm ARM DDI 0487 N.a, D24.2.211 and D24.2.220),
/// so an exception before this is lost, and the CPU with it.
pub fn init_cpu(cpu: usize) {
    assert!(cpu < MAX_CPUS);
    #[cfg(not(test))]
    // SAFETY: the pointer is to this CPU's own element of the array, and the vectors are
    // complete.
    unsafe {
        asm!(
            "msr tpidr_el1, {mach}",
            "isb",
            "adrp {tmp}, {vectors}",
            "add {tmp}, {tmp}, :lo12:{vectors}",
            "msr vbar_el1, {tmp}",
            "msr mdscr_el1, xzr",
            "msr oslar_el1, xzr",
            "isb",
            mach = in(reg) port::mach::base() + cpu * size_of::<port::mach::Mach>(),
            tmp = out(reg) _,
            vectors = sym entry::exception_vectors,
            options(nostack, preserves_flags),
        );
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

/// Enter the user mode at `entry` with the stack pointer `sp`, starting the
/// program with its arguments: the argument count goes to x0 and the user
/// address of the (pointer, length) pair array to x1, TPIDR_EL0 is `thread`, every other general
/// register is zeroed, and `eret` lands in user mode with interrupts
/// unmasked.  Interrupts are masked first and stay masked until the `eret`:
/// taking one overwrites ELR_EL1 and SPSR_EL1, and the `eret` would then go
/// to the kernel address the interrupt returned to.  This never returns: the
/// process's next run enters here again, and the first return to user mode
/// leaves the kernel for good.
///
/// The kernel stack is reset to the top of the slot the call runs on
/// before the `eret`, with `mov sp`: at EL1 the kernel runs on SP_EL1 —
/// SPSel.SP is 1 — and that is the current stack pointer, which `mov sp`
/// writes; the SP_EL1 system register is only accessible from EL2 and
/// above, where `msr sp_el1` is defined, and the instruction is UNDEFINED
/// at EL1.  Every other return to user mode goes through the trap path's
/// epilogue, which restores the stack to the depth the exception was taken
/// at; this `eret` bypasses that epilogue, so without the reset the stack
/// would stay where the calls of the process's first run left it, and the
/// program's first exception — taken on it, with its frame and the trap
/// path's chain below it — would run into the guard under the stack.
#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_enter_user_args(
    entry: usize,
    sp: usize,
    argc: usize,
    argv: usize,
    thread: usize,
) {
    let sp_now: usize;
    // SAFETY: reads the stack pointer into a register and writes nothing.
    unsafe {
        asm!(
            "mov {sp}, sp",
            sp = out(reg) sp_now,
            options(nomem, nostack, preserves_flags)
        );
    }
    let ksp = crate::kstack::slot_top_at(sp_now);
    // SAFETY: the machine operations are register writes, a write of the
    // stack pointer, and `eret` to the caller's target.  `entry`, `sp`,
    // `thread`, `argc` and `argv` are consumed into ELR_EL1, SP_EL0, TPIDR_EL0, x0 and x1
    // before the other general registers are zeroed — x0 and x1 hold the
    // argument count and the pair array's address, so they are not zeroed
    // — so clearing the rest is safe, no interrupt can overwrite ELR_EL1
    // or SPSR_EL1 before the `eret` uses them, and SPSR_EL1's EL0t mode
    // leaves interrupts unmasked.  The interrupts are masked before the
    // stack is moved to the top of the slot the call runs on, the depth
    // the exception entry test passes at and the context switch starts a
    // run at; the move writes no register the `eret` reads, and nothing
    // uses the stack after it, since the remaining instructions touch no
    // memory.
    unsafe {
        asm!(
            "msr DAIFSet, #2",
            "msr sp_el0, {sp}",
            "mov sp, {ksp}",
            "msr elr_el1, {entry}",
            "msr tpidr_el0, {thread}",
            "mov x0, {argc}",
            "mov x1, {argv}",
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
            "msr spsr_el1, xzr",
            "eret",
            sp = in(reg) sp,
            ksp = in(reg) ksp,
            entry = in(reg) entry,
            argc = in(reg) argc,
            argv = in(reg) argv,
            thread = in(reg) thread,
            options(noreturn),
        );
    }
}

/// The number of saved user states the machine keeps: one for every
/// process slot, so every child [`port::proc::rfork`] makes can hold its
/// state until it first runs.  A state is a trap frame — some 300 bytes —
/// in a static array, because the kernel stack is 16 KiB and a state
/// outlives the call that made it.
#[cfg(not(test))]
const FORK_STATES_MAX: usize = port::proc::NPROC;

/// The saved user states by slot, `None` a free slot.  The lock masks
/// interrupts while held, so two state operations cannot interleave.
#[cfg(not(test))]
static FORK_STATES: IrqLock<[Option<TrapFrame>; FORK_STATES_MAX]> =
    IrqLock::new("fork_states", [const { None }; FORK_STATES_MAX]);

/// Make the saved user state a child of [`port::proc::rfork`] starts
/// from: the trap frame the handle `frame` names — the running process's
/// current system call's, on its kernel stack — with the call's return
/// value zeroed, so the child returns from the call with 0 and goes on at
/// the instruction after it.  The frame's link is already that
/// instruction — the `svc` exception saved it as it was taken — so it is
/// left as it is.  Returns the state's handle, or
/// [`port::arch::NO_FORK_STATE`] when the machine has none left.
///
/// # Safety
/// `frame` must name the running process's current system call's trap
/// frame, readable for the length of the call: the state holds a copy, so
/// the frame itself is left as the trap path finds it.
#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fork_state(frame: usize) -> usize {
    // SAFETY: as the function's safety comment says.
    let mut frame = unsafe { *(frame as *const TrapFrame) };
    frame.x0 = 0;
    FORK_STATES.with(|states| {
        for (idx, slot) in states.iter_mut().enumerate() {
            if slot.is_none() {
                *slot = Some(frame);
                return idx + 1;
            }
        }
        port::arch::NO_FORK_STATE
    })
}

/// Free the saved user state `handle` names, so its slot holds no state
/// again.  Panics when the handle names no state, as [`arch_aspace_free`]
/// does for a space it does not hold, rather than free nothing in
/// silence.
#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fork_state_free(handle: usize) {
    let Some(idx) = handle.checked_sub(1).filter(|idx| *idx < FORK_STATES_MAX) else {
        panic!("fork: free of unknown saved state {handle}");
    };
    FORK_STATES.with(|states| {
        if states[idx].take().is_none() {
            panic!("fork: saved state {handle} was already freed");
        }
    });
}

/// Enter the user mode from the saved user state `handle`: the state's
/// registers are loaded — SP_EL0, TPIDR_EL0, ELR_EL1 and SPSR_EL1 among
/// them — the state is freed, and `eret` lands in the user program at the
/// state's link with the state's interrupt state, so a child of
/// [`port::proc::rfork`] returns from the call it was forked in with 0
/// and goes on from there.  This never returns: the state named a system
/// call's frame, and the user program runs until an exception takes it
/// back to the kernel.  The state is taken out of its slot before the
/// registers are loaded, so the slot holds no state once the child runs
/// it: the run that enters it frees the state, and the scheduler finds
/// none to free a second time when the child ends.  Interrupts are masked first and stay
/// masked until the `eret`, as [`arch_enter_user_args`] masks them: taking one
/// overwrites ELR_EL1 and SPSR_EL1, and the `eret` would then go to the
/// kernel address the interrupt returned to.
#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_enter_user_state(handle: usize) {
    let Some(idx) = handle.checked_sub(1).filter(|idx| *idx < FORK_STATES_MAX) else {
        panic!("fork: enter of unknown saved state {handle}");
    };
    let frame = FORK_STATES
        .with(|states| states[idx].take())
        .unwrap_or_else(|| panic!("fork: saved state {handle} was already freed"));
    // SAFETY: the frame is a local copy the state owned, read for the
    // length of the call, and the machine's registers are loaded from it
    // and the call never returns to here.
    unsafe { enter_user_frame(core::ptr::addr_of!(frame)) };
}

/// Load the registers of the saved frame at `frame` — in x0, the first
/// argument as the machine's convention has it — and `eret` into the user
/// program they name.  This is naked, as the trap path's entry is: the
/// loads write every general register, so the frame's address is read
/// from x0 until the last load, the pair that restores x0 and x1, which
/// reads its address before it writes them; the four system registers go
/// first through x1, whose own value the last pair restores.  Interrupts
/// are masked first and stay masked until the `eret`, as
/// [`arch_enter_user_args`] masks them: taking one overwrites ELR_EL1 and
/// SPSR_EL1, and the `eret` would then go to the kernel address the
/// interrupt returned to.  The frame's SPSR_EL1 is the parent's at the
/// call — an EL0 mode with interrupts unmasked, since user mode cannot
/// mask them — so user mode starts with them enabled.
///
/// The kernel stack is reset to the top of its slot, as [`arch_enter_user_args`] resets it, so that
/// the frame of the program's next entry is at the top, where [`arch_user_registers`] reads it.
/// The frame that is loaded here is below that by then, and nothing writes the stack before the
/// `eret`.
///
/// # Safety
/// `frame` must name a readable trap frame for the length of the call.
#[cfg(not(test))]
#[unsafe(naked)]
unsafe extern "C" fn enter_user_frame(_frame: *const TrapFrame) {
    core::arch::naked_asm!(
        "msr DAIFSet, #2",
        "mov x1, sp",
        "orr x1, x1, #{in_slot}",
        "add x1, x1, #1",
        "mov sp, x1",
        "ldr x1, [x0, #{o_sp_el0}]",
        "msr sp_el0, x1",
        "ldr x1, [x0, #{o_tpidr}]",
        "msr tpidr_el0, x1",
        "ldr x1, [x0, #{o_elr}]",
        "msr elr_el1, x1",
        "ldr x1, [x0, #{o_spsr}]",
        "msr spsr_el1, x1",
        "ldp x2, x3, [x0, #{o_x2}]",
        "ldp x4, x5, [x0, #{o_x4}]",
        "ldp x6, x7, [x0, #{o_x6}]",
        "ldp x8, x9, [x0, #{o_x8}]",
        "ldp x10, x11, [x0, #{o_x10}]",
        "ldp x12, x13, [x0, #{o_x12}]",
        "ldp x14, x15, [x0, #{o_x14}]",
        "ldp x16, x17, [x0, #{o_x16}]",
        "ldp x18, x19, [x0, #{o_x18}]",
        "ldp x20, x21, [x0, #{o_x20}]",
        "ldp x22, x23, [x0, #{o_x22}]",
        "ldp x24, x25, [x0, #{o_x24}]",
        "ldp x26, x27, [x0, #{o_x26}]",
        "ldp x28, x29, [x0, #{o_x28}]",
        "ldr x30, [x0, #{o_x30}]",
        "ldp x0, x1, [x0]",
        "eret",
        in_slot = const crate::kstack::SLOT_SIZE - 1,
        o_sp_el0 = const core::mem::offset_of!(TrapFrame, sp_el0),
        o_tpidr = const core::mem::offset_of!(TrapFrame, tpidr_el0),
        o_elr = const core::mem::offset_of!(TrapFrame, elr_el1),
        o_spsr = const core::mem::offset_of!(TrapFrame, spsr_el1),
        o_x2 = const core::mem::offset_of!(TrapFrame, x2),
        o_x4 = const core::mem::offset_of!(TrapFrame, x4),
        o_x6 = const core::mem::offset_of!(TrapFrame, x6),
        o_x8 = const core::mem::offset_of!(TrapFrame, x8),
        o_x10 = const core::mem::offset_of!(TrapFrame, x10),
        o_x12 = const core::mem::offset_of!(TrapFrame, x12),
        o_x14 = const core::mem::offset_of!(TrapFrame, x14),
        o_x16 = const core::mem::offset_of!(TrapFrame, x16),
        o_x18 = const core::mem::offset_of!(TrapFrame, x18),
        o_x20 = const core::mem::offset_of!(TrapFrame, x20),
        o_x22 = const core::mem::offset_of!(TrapFrame, x22),
        o_x24 = const core::mem::offset_of!(TrapFrame, x24),
        o_x26 = const core::mem::offset_of!(TrapFrame, x26),
        o_x28 = const core::mem::offset_of!(TrapFrame, x28),
        o_x30 = const core::mem::offset_of!(TrapFrame, x30),
    );
}

const _: () = assert!(size_of::<TrapFrame>() == size_of::<port::arch::UserContext>());
const _: () = assert!(align_of::<TrapFrame>() <= align_of::<port::arch::UserContext>());

/// The user stack pointer in `frame`.
///
/// # Safety
/// `frame` must name the trap frame of the running process's entry from user mode, which
/// nothing else uses during the call.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_sp(frame: usize) -> usize {
    // SAFETY: as the function's safety comment says.
    unsafe { (*(frame as *const TrapFrame)).sp_el0 as usize }
}

/// The registers that a debugger sees of `frame`.
fn registers_of(frame: &TrapFrame) -> port::arch::UserRegisters {
    let general = frame as *const TrapFrame as *const [u64; 31];
    let mut registers = [0; 34];
    // SAFETY: x0 to x30 are the first 31 words of a frame.
    registers[..31].copy_from_slice(unsafe { &*general });
    registers[31..].copy_from_slice(&[frame.sp_el0, frame.elr_el1, frame.spsr_el1]);
    registers
}

/// Write the user registers in the trap frame at the top of the kernel stack `stack` to
/// `registers`.
///
/// # Safety
/// The process with the stack has entered the kernel from user mode, and does not run during the
/// call.  `registers` must be writable.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_registers(
    stack: usize,
    registers: *mut port::arch::UserRegisters,
) {
    let frame = crate::kstack::slot_top(stack) - size_of::<TrapFrame>();
    // SAFETY: as the function's safety comment says: every way to user mode leaves the stack
    // pointer at the top of the stack, so the frame of the next entry is right below it.
    unsafe { registers.write(registers_of(&*(frame as *const TrapFrame))) };
}

/// The bits of SPSR_EL1 that a debugger may change: N, Z, C and V.
const SPSR_FLAGS: u64 = 0xf << 28;

/// Have the user registers in `frame` be `registers`.  Of the state only the [`SPSR_FLAGS`] are
/// taken, so the return is to user mode as before.
fn set_registers(frame: &mut TrapFrame, registers: &port::arch::UserRegisters) {
    let general = frame as *mut TrapFrame as *mut [u64; 31];
    // SAFETY: x0 to x30 are the first 31 words of a frame.
    unsafe { (*general).copy_from_slice(&registers[..31]) };
    (frame.sp_el0, frame.elr_el1) = (registers[31], registers[32]);
    frame.spsr_el1 = frame.spsr_el1 & !SPSR_FLAGS | registers[33] & SPSR_FLAGS;
}

/// Change the trap frame at the top of the kernel stack `stack` as [`set_registers`] says.
///
/// # Safety
/// As for [`arch_user_registers`], but `registers` must be readable.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_set_user_registers(
    stack: usize,
    registers: *const port::arch::UserRegisters,
) {
    let frame = crate::kstack::slot_top(stack) - size_of::<TrapFrame>();
    // SAFETY: as in `arch_user_registers`, and nobody else uses the frame of a process that does
    // not run.
    unsafe { set_registers(&mut *(frame as *mut TrapFrame), &*registers) };
}

/// The bit of SPSR_EL1 that lets a program do one instruction before the return traps, when
/// [`MDSCR_STEP`] is set, and in the state that a trap saves whether it has not done it (Arm ARM
/// DDI 0487 C.a, D2.12.5, Table D2-25).  So a frame can go back as it is, whatever came first.
const SPSR_STEP: u64 = 1 << 21;

/// The bit of MDSCR_EL1 that has a return to a program trap: at once, or as [`SPSR_STEP`] says.
const MDSCR_STEP: u64 = 1 << 0;

/// Set [`SPSR_STEP`] in the trap frame at the top of the kernel stack `stack`.
///
/// # Safety
/// As for [`arch_set_user_registers`].
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_set_user_step(stack: usize) {
    let frame = crate::kstack::slot_top(stack) - size_of::<TrapFrame>();
    // SAFETY: as in `arch_set_user_registers`.
    unsafe { (*(frame as *mut TrapFrame)).spsr_el1 |= SPSR_STEP };
}

/// Set [`MDSCR_STEP`] on this CPU.  The `eret` looks at it, so it has to be synchronized before
/// that (D2.12.10).  The kernel itself takes no debug exception, as MDSCR_EL1.KDE is 0.
///
/// # Safety
/// Interrupts must be masked until the return to user mode.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_step_user() {
    set_mdscr(MDSCR_STEP);
}

/// Clear [`MDSCR_STEP`] on this CPU, if it is set, as an entry from user mode does.
fn end_step() {
    let mdscr: u64;
    // SAFETY: reading the register has no side effects.
    unsafe { asm!("mrs {}, mdscr_el1", out(reg) mdscr, options(nomem, nostack, preserves_flags)) };
    if mdscr & MDSCR_STEP != 0 {
        set_mdscr(0);
    }
}

/// Have MDSCR_EL1 be `value`, of which nothing but [`MDSCR_STEP`] is ever used.
fn set_mdscr(value: u64) {
    // SAFETY: the register changes only when a return to user mode traps.
    unsafe {
        asm!("msr mdscr_el1, {}", "isb", in(reg) value, options(nomem, nostack, preserves_flags))
    };
}

/// The registers in `context` from which the program's stack is walked.
///
/// # Safety
/// `context` must be readable and hold a trap frame.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_links(
    context: *const port::arch::UserContext,
) -> port::arch::Links {
    // SAFETY: as the function's safety comment says.
    let frame = unsafe { &*context.cast::<TrapFrame>() };
    let [pc, lr, fp] = [frame.elr_el1, frame.x30, frame.x29].map(|word| word as usize);
    port::arch::Links { pc, lr, fp }
}

/// Copy `frame` whole to `kept`, and change it so that the exception return enters
/// `handler` with the stack pointer and first argument `sp` and the second `len`.
/// SPSR_EL1 is that of [`arch_enter_user_args`]: EL0 with every interrupt unmasked.  The other
/// general registers are zeroed, and TPIDR_EL0 stays.  A step ends with the call that goes back to
/// `kept`.
///
/// # Safety
/// As for [`arch_user_sp`], and `kept` must be writable.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_note_enter(
    frame: usize,
    kept: *mut port::arch::UserContext,
    handler: usize,
    sp: usize,
    len: usize,
) {
    // SAFETY: as the function's safety comment says, and a context has the room and
    // the alignment of a frame.
    unsafe {
        let frame = &mut *(frame as *mut TrapFrame);
        let kept = kept.cast::<TrapFrame>();
        kept.write(*frame);
        (*kept).spsr_el1 &= !SPSR_STEP;
        start_at(frame, handler, sp, [sp, len]);
    }
}

/// Change `frame` so that the exception return goes to `pc` at EL0, with every interrupt unmasked,
/// the stack pointer `sp`, the arguments `args`, and every other general register zero.
fn start_at(frame: &mut TrapFrame, pc: usize, sp: usize, args: [usize; 2]) {
    let general = frame as *mut TrapFrame as *mut [u64; 31];
    // SAFETY: x0 to x30 are the first 31 words of a frame.
    unsafe { *general = [0; 31] };
    [frame.x0, frame.x1] = args.map(|arg| arg as u64);
    (frame.sp_el0, frame.elr_el1, frame.spsr_el1) = (sp as u64, pc as u64, 0);
}

/// Change `frame` so that the exception return starts the program at `entry` as
/// [`arch_enter_user_args`] does.
///
/// # Safety
/// As for [`arch_user_sp`].
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_start(
    frame: usize,
    entry: usize,
    sp: usize,
    argc: usize,
    argv: usize,
) {
    // SAFETY: as the function's safety comment says.
    let frame = unsafe { &mut *(frame as *mut TrapFrame) };
    start_at(frame, entry, sp, [argc, argv]);
    frame.tpidr_el0 = 0;
}

/// Copy `kept` back to `frame`, and return its x0, which the return of a system call
/// writes again.
///
/// # Safety
/// As for [`arch_note_enter`], which must have filled `kept`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_note_leave(
    frame: usize,
    kept: *const port::arch::UserContext,
) -> u64 {
    // SAFETY: as the function's safety comment says.
    unsafe {
        let frame = frame as *mut TrapFrame;
        *frame = kept.cast::<TrapFrame>().read();
        (*frame).x0
    }
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fork_state(_frame: usize) -> usize {
    port::arch::NO_FORK_STATE
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fork_state_free(_handle: usize) {}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_enter_user_state(_handle: usize) {}

#[cfg(test)]
std::thread_local! {
    static TEST_MASKED: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    static TEST_CPU_ID: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// Set the number of the CPU that this thread is.
#[cfg(test)]
pub fn set_test_cpu_id(id: usize) {
    TEST_CPU_ID.set(id);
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
    TEST_CPU_ID.get()
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_enter_user_args(
    _entry: usize,
    _sp: usize,
    _argc: usize,
    _argv: usize,
    _thread: usize,
) {
}

#[cfg(test)]
mod tests {
    use super::*;
    use port::arch::{UserContext, note_enter, note_leave, user_sp};

    /// A program's access where no page is may be made again, and a write that a level 3 permission
    /// stops: not a read or a fetch that a permission stops, another fault or an abort in the kernel.
    #[test]
    fn only_what_a_neighbour_or_a_copy_can_cause_is_retried() {
        let access = |class: u64, iss: u64| access(&EsrEl1(class << 26 | iss));
        for status in 0x4..=0x7 {
            assert_eq!(access(0x24, 1 << 6 | status), Some(Access::Write));
            assert_eq!(access(0x24, status), Some(Access::Read));
            assert_eq!(access(0x20, status), Some(Access::Read));
            for class in [0x25, 0x21, 0x15, 0x3c] {
                assert_eq!(access(class, 1 << 6 | status), None, "{class:#x}");
            }
        }
        assert_eq!(access(0x24, 1 << 24 | 0x4f), Some(Access::Write));
        for (class, iss) in [(0x24, 0x0f), (0x24, 0x4b), (0x24, 0x4e), (0x24, 0x61), (0x24, 0x03)] {
            assert_eq!(access(class, iss), None, "{class:#x} {iss:#x}");
        }
        for class in [0x25, 0x20, 0x15] {
            assert_eq!(access(class, 0x4f), None, "{class:#x}");
        }
    }

    /// A read or a fetch is made again when there is a page by now, a write when the process has it
    /// for its own, and nothing else is looked at.
    #[test]
    fn a_fault_looks_at_the_page_again() {
        // SAFETY: a frame is words, and any value is one of them.
        let mut frame: TrapFrame = unsafe { core::mem::transmute(numbered()) };
        frame.far_el1 = 0x5008;
        let mut look = |esr, owned, is_there| {
            frame.esr_el1 = EsrEl1(esr);
            let looked = core::cell::Cell::new("");
            let own_page = |addr| {
                assert_eq!(addr, 0x5008);
                looked.set("write");
                owned
            };
            let is_user_page = |addr| {
                assert_eq!(addr, 0x5008);
                looked.set("read");
                is_there
            };
            (look_again(&frame, own_page, is_user_page), looked.get())
        };
        for esr in [0x24 << 26 | 0x7, 0x20 << 26 | 0x7] {
            assert_eq!(look(esr, Owned::NoMemory, true), (Owned::Yes, "read"));
            assert_eq!(look(esr, Owned::Yes, false), (Owned::NotWritable, "read"));
        }
        for owned in [Owned::Yes, Owned::NotWritable, Owned::NoMemory] {
            assert_eq!(look(0x24 << 26 | 0x47, owned, false), (owned, "write"));
        }
        assert_eq!(look(0x20 << 26 | 0xf, Owned::Yes, true), (Owned::NotWritable, ""));
    }

    /// A process goes on after a fault only when it has the page, and otherwise ends with a
    /// reason that says whether it was for want of memory.
    #[test]
    fn a_write_without_memory_ends_the_process() {
        // SAFETY: a frame is words, and any value is one of them.
        let mut frame: TrapFrame = unsafe { core::mem::transmute(numbered()) };
        frame.esr_el1 = EsrEl1(0x24 << 26 | 0x4f);
        (frame.far_el1, frame.elr_el1) = (0x5000, 0x1000);
        let end = |owned| end_after_fault(&frame, owned).map(|reason| reason.to_string());
        assert_eq!(end(Owned::Yes), None);
        let refused = "fault: data abort at 0x5000 pc 0x1000 status 0xf";
        assert_eq!(end(Owned::NotWritable).as_deref(), Some(refused));
        let no_memory = "fault: out of memory for a write at 0x5000 pc 0x1000";
        assert_eq!(end(Owned::NoMemory).as_deref(), Some(no_memory));
    }

    /// A debugger sees x0 to x30, then the stack pointer of the program and not the kernel's, and
    /// where and in what state it was.
    #[test]
    fn the_registers_of_a_frame_are_in_order() {
        let words = numbered();
        // SAFETY: a frame is words, and any value is one of them.
        let frame: TrapFrame = unsafe { core::mem::transmute(words) };
        let registers = registers_of(&frame);
        assert_eq!(registers[..31], words[..31]);
        assert_eq!(registers[31..], [frame.sp_el0, frame.elr_el1, frame.spsr_el1]);
    }

    /// A new program has its arguments and nothing of the one that was there before.
    #[test]
    fn a_program_starts_clean() {
        // SAFETY: a frame is words, and any value is one of them.
        let mut frame: TrapFrame = unsafe { core::mem::transmute(numbered()) };
        port::arch::user_start(&raw mut frame as usize, 0x1_2340, 0x7_0000, 3, 0x7_0010);
        let registers = registers_of(&frame);
        assert_eq!((registers[0], registers[1], &registers[2..31]), (3, 0x7_0010, &[0; 29][..]));
        assert_eq!((registers[31..].to_vec(), frame.tpidr_el0), (vec![0x7_0000, 0x1_2340, 0], 0));
    }

    /// A `brk` is a panic with one number only, whatever else the syndrome holds.
    #[test]
    fn a_brk_is_a_panic_by_its_number() {
        // SAFETY: a frame is words, and any value is one of them.
        let mut frame: TrapFrame = unsafe { core::mem::transmute(numbered()) };
        let mut reason = |number: u16| {
            frame.esr_el1 = EsrEl1(0x3c << 26 | 1 << 25 | u64::from(number));
            user_death_reason(&frame).to_string()
        };
        let ours = port::proc::PANIC_TRAP;
        assert_eq!(reason(ours), "panic");
        for other in [0, 1, ours - 1, ours + 1, ours ^ 0x8000, ours & 0xff, u16::MAX] {
            assert_eq!(reason(other), "breakpoint", "{other:#x}");
        }
    }

    /// The stack of a program is walked from its own registers, in a frame and in a kept one.
    #[test]
    fn the_links_are_the_programs() {
        // SAFETY: a frame is words, and any value is one of them.
        let mut frame: TrapFrame = unsafe { core::mem::transmute(numbered()) };
        let is_right = |links: port::arch::Links| {
            assert_eq!((links.fp, links.lr, links.pc), (129, 130, 134));
        };
        is_right(port::arch::user_links(&raw mut frame as usize));
        let mut kept = UserContext::empty();
        note_enter(&raw mut frame as usize, &mut kept, 0x1_2340, 0x7_0000, 9);
        is_right(port::arch::kept_links(&kept));
    }

    /// A debugger changes the registers and the flags, and neither the level that the return goes
    /// to, nor the interrupts, nor anything else of a frame.
    #[test]
    fn registers_that_are_set_leave_the_level() {
        for before in [0, 0x8000_0000, 0x5] {
            // SAFETY: a frame is words, and any value is one of them.
            let mut frame: TrapFrame = unsafe { core::mem::transmute(numbered()) };
            frame.spsr_el1 = before;
            let mut registers: port::arch::UserRegisters = core::array::from_fn(|i| 500 + i as u64);
            registers[33] = !0x1000_0000;
            set_registers(&mut frame, &registers);
            let level = before & !SPSR_FLAGS;
            assert_eq!(registers_of(&frame)[..33], registers[..33]);
            assert_eq!(frame.spsr_el1, level | 0xe000_0000);
            // SAFETY: as above.
            let words: [u64; size_of::<TrapFrame>() / 8] = unsafe { core::mem::transmute(frame) };
            let changed = [32, 34, 35];
            assert!((31..words.len()).all(|i| changed.contains(&i) || words[i] == numbered()[i]));
        }
    }

    /// A note's handler has nothing of a step that was cut off, and neither has what it interrupts.
    #[test]
    fn a_note_ends_a_step() {
        // SAFETY: a frame is words, and any value is one of them.
        let mut frame: TrapFrame = unsafe { core::mem::transmute(numbered()) };
        frame.spsr_el1 = 0x8000_0000 | SPSR_STEP;
        let handle = &raw mut frame as usize;
        let mut kept = UserContext::empty();
        note_enter(handle, &mut kept, 0x1_2340, 0x7_0000, 9);
        assert_eq!(frame.spsr_el1, 0);
        note_leave(&raw mut frame as usize, &kept);
        assert_eq!(frame.spsr_el1, 0x8000_0000);
    }

    /// A frame with a different value in each word.
    fn numbered() -> [u64; size_of::<TrapFrame>() / 8] {
        core::array::from_fn(|i| 100 + i as u64)
    }

    /// The entry of a note handler has nothing of what it interrupts in its registers but
    /// the thread's, and the state of a new program at EL0.  Its end brings every word of
    /// the frame back, whatever the handler had in it.
    #[test]
    fn a_note_handler_starts_clean_and_goes_back() {
        const WORDS: usize = size_of::<TrapFrame>() / 8;
        // SAFETY: a frame is made of 64-bit words, any of which may have any value.
        let mut frame: TrapFrame = unsafe { core::mem::transmute(numbered()) };
        let handle = &raw mut frame as usize;
        let mut kept = UserContext::empty();
        assert_eq!(user_sp(handle), frame.sp_el0 as usize);

        let handle = &raw mut frame as usize;
        note_enter(handle, &mut kept, 0x1_2340, 0x7_0000, 9);
        // SAFETY: as above.
        let words: [u64; WORDS] = unsafe { core::mem::transmute(frame) };
        assert_eq!((words[0], words[1], &words[2..31]), (0x7_0000, 9, &[0; 29][..]));
        assert_eq!((frame.sp_el0, frame.elr_el1, frame.spsr_el1), (0x7_0000, 0x1_2340, 0));
        assert_eq!(frame.tpidr_el0, 133);

        // SAFETY: as above.
        frame = unsafe { core::mem::transmute::<[u64; WORDS], TrapFrame>([u64::MAX; WORDS]) };
        assert_eq!(note_leave(&raw mut frame as usize, &kept), 100);
        // SAFETY: as above.
        let words: [u64; WORDS] = unsafe { core::mem::transmute(frame) };
        assert_eq!(words, numbered());
    }
}
