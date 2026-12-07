use core::arch::naked_asm;
use core::fmt;

#[derive(Copy, Clone)]
#[repr(C)]
pub struct Context {
    pub x19: u64,
    pub x20: u64,
    pub x21: u64,
    pub x22: u64,
    pub x23: u64,
    pub x24: u64,
    pub x25: u64,
    pub x26: u64,
    pub x27: u64,
    pub x28: u64,
    pub x29: u64, // Frame pointer
    pub x30: u64, // Link register (return address)
    pub sp: u64,
    pub spsr: u64,
}

impl Context {
    pub fn set_return(&mut self, addr: u64) {
        self.x30 = addr;
    }

    pub fn set_stack_pointer(&mut self, addr: u64) {
        self.sp = addr;
    }
}

impl fmt::Debug for Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Context")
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
            .field("spsr", &format_args!("{:#018x}", self.spsr))
            .finish()
    }
}

#[unsafe(naked)]
pub(crate) unsafe extern "C" fn swtch(from: *mut *mut Context, to: &Context) {
    naked_asm!(
        r#"
        // (1) Save callee-saved and other registers onto the caller's stack.
        // We do this so that when we call swtch again (giving this stack pointer
        // as the 'to' address),
        stp x19, x20, [sp, #-16]!
        stp x21, x22, [sp, #-16]!
        stp x23, x24, [sp, #-16]!
        stp x25, x26, [sp, #-16]!
        stp x27, x28, [sp, #-16]!
        stp x29, x30, [sp, #-16]!
        mov x4, sp
        mrs x5, spsr_el1
        stp x4, x5, [sp, #-16]!

        // (2) Switch stacks.  Once this section completes we will be in the
        // context of the process referred to by the 'to' argument.

        str x4, [x0]  // Store current SP to first argument (old context)
        mov sp, x1    // Load new SP from second argument (new context)

        // (3) Load the process registers (typically previously saved in (1) during
        // a previous invocation of this subroutine).
        ldp x19, x20, [sp], #16
        ldp x21, x22, [sp], #16
        ldp x23, x24, [sp], #16
        ldp x25, x26, [sp], #16
        ldp x27, x28, [sp], #16
        ldp x29, x30, [sp], #16
        ldp x4, x5, [sp], #16       // Discarding the sp - is that ok?
        msr spsr_el1, x5

        msr elr_el1, x30

        // Return to location in elr_el1
        eret
"#,
    );
}
