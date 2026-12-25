use core::arch::naked_asm;
use core::cell::SyncUnsafeCell;
use core::fmt;
use core::mem::offset_of;
use core::sync::atomic::{AtomicUsize, Ordering};

// Process state, saved/restored on call to swtch
#[repr(C)]
pub struct Label {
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
    x30: u64, // Link register (return address)
    sp: u64,
}

impl Label {
    pub const fn empty() -> Label {
        Label {
            x19: 0,
            x20: 0,
            x21: 0,
            x22: 0,
            x23: 0,
            x24: 0,
            x25: 0,
            x26: 0,
            x27: 0,
            x28: 0,
            x29: 0,
            x30: 0,
            sp: 0,
        }
    }

    /// A label that starts `entry` on a new stack when first switched to.
    pub fn new(stack_top: u64, entry: extern "C" fn() -> !) -> Label {
        debug_assert!(
            stack_top.is_multiple_of(16),
            "stack top {stack_top:#x} isn't 16-byte aligned"
        );
        Label { x30: entry as usize as u64, sp: stack_top, ..Label::empty() }
    }
}

impl fmt::Debug for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Label")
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
            .finish()
    }
}

/// Suspend the running process state into `save` and resume `next` on return.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn swtch(save: *mut Label, next: *const Label) {
    naked_asm!(
        r#"
        // Save the callee-saved registers and SP into `save`
        stp x19, x20, [x0, #{x19}]
        stp x21, x22, [x0, #{x21}]
        stp x23, x24, [x0, #{x23}]
        stp x25, x26, [x0, #{x25}]
        stp x27, x28, [x0, #{x27}]
        stp x29, x30, [x0, #{x29}]
        mov x9, sp
        str x9, [x0, #{sp}]

        // Load them from `next`
        ldp x19, x20, [x1, #{x19}]
        ldp x21, x22, [x1, #{x21}]
        ldp x23, x24, [x1, #{x23}]
        ldp x25, x26, [x1, #{x25}]
        ldp x27, x28, [x1, #{x27}]
        ldp x29, x30, [x1, #{x29}]
        ldr x9, [x1, #{sp}]
        mov sp, x9

        ret
        "#,
        x19 = const offset_of!(Label, x19),
        x21 = const offset_of!(Label, x21),
        x23 = const offset_of!(Label, x23),
        x25 = const offset_of!(Label, x25),
        x27 = const offset_of!(Label, x27),
        x29 = const offset_of!(Label, x29),
        sp = const offset_of!(Label, sp),
    );
}

/// The self-test stack runs with interrupts on, so it lives in a 32 KiB
/// slot aligned to 32 KiB, like a kernel stack: the lower 16 KiB is never
/// used, and the upper 16 KiB is the stack, so bit 14 of any address in it
/// is 1 and the exception entry test in trap.rs passes on it.
const SELFTEST_STACK_SIZE: usize = 32 * 1024;

#[repr(C, align(32768))]
struct SelfTestStack([u8; SELFTEST_STACK_SIZE]);

static SELFTEST_STACK: SyncUnsafeCell<SelfTestStack> =
    SyncUnsafeCell::new(SelfTestStack([0; SELFTEST_STACK_SIZE]));
static SELFTEST_BOOT: SyncUnsafeCell<Label> = SyncUnsafeCell::new(Label::empty());
static SELFTEST_THREAD: SyncUnsafeCell<Label> = SyncUnsafeCell::new(Label::empty());
static SELFTEST_STEP: AtomicUsize = AtomicUsize::new(0);

fn selftest_step(expected: usize) {
    let step = SELFTEST_STEP.fetch_add(1, Ordering::Relaxed);
    assert!(step == expected, "swtch self-test: expected step {expected}, was at {step}");
}

/// Switch to a second stack and back, twice.
pub(crate) fn selftest() {
    let stack_top = SELFTEST_STACK.get().wrapping_add(1).addr() as u64;

    unsafe {
        SELFTEST_THREAD.get().write(Label::new(stack_top, selftest_thread));

        selftest_step(0);
        swtch(SELFTEST_BOOT.get(), SELFTEST_THREAD.get());
        selftest_step(2);
        swtch(SELFTEST_BOOT.get(), SELFTEST_THREAD.get());
        selftest_step(4);
    }
}

extern "C" fn selftest_thread() -> ! {
    let local = 0u8;
    let local_addr = (&raw const local).addr();
    let stack = SELFTEST_STACK.get().addr();
    assert!(
        (stack..stack + SELFTEST_STACK_SIZE).contains(&local_addr),
        "swtch self-test: not on the new stack"
    );

    unsafe {
        selftest_step(1);
        swtch(SELFTEST_THREAD.get(), SELFTEST_BOOT.get());
        selftest_step(3);
        swtch(SELFTEST_THREAD.get(), SELFTEST_BOOT.get());
    }
    panic!("swtch self-test: resumed a finished thread");
}
