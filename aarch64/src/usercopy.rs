//! Copies between the kernel's memory and the running process's, which stop at a fault on the
//! process's memory instead of stopping the kernel.
//!
//! Each access to user memory is an unprivileged load or store, which the machine allows only if
//! the program could make it itself (Arm ARM DDI 0487 N.a, C6.2, LDTR and STTR).  The addresses of
//! these instructions, and of no others, are in a table.  When one of them faults, [`resume`] has
//! the copy return how far it came and where the fault was.  A fault of the kernel's side of
//! a copy stops the kernel, as any other does.
//!
//! Both copies take the destination in x0, the source in x1 and the length in x2, and go on in
//! steps of 64 bytes, then of 8, then of 1.  Before the last, the one from the program goes by 4
//! once, so that a word is read whole.  x3 keeps the length.  x2 is what is left, and changes only
//! at the end of a step, so a step that faults in the middle doesn't count.  `user_copy_end`
//! returns the count, with what is in x1 as the address of the fault.

use port::arch::Copied;

core::arch::global_asm!(
    r#"
    .macro user_access instruction:vararg
    9:
        \instruction
        .pushsection .rodata.user_accesses, "a"
        .quad 9b
        .popsection
    .endm

    .pushsection .rodata.user_accesses, "a"
    .balign 8
    user_accesses:
    .popsection

    .pushsection .text.user_copy, "ax", %progbits
    .balign 64
    .globl user_copy_in
    .type user_copy_in, %function
user_copy_in:
        mov x3, x2
    1:
        cmp x2, #64
        b.lo 2f
        user_access ldtr x4, [x1]
        user_access ldtr x5, [x1, #8]
        user_access ldtr x6, [x1, #16]
        user_access ldtr x7, [x1, #24]
        user_access ldtr x8, [x1, #32]
        user_access ldtr x9, [x1, #40]
        user_access ldtr x10, [x1, #48]
        user_access ldtr x11, [x1, #56]
        add x1, x1, #64
        stp x4, x5, [x0]
        stp x6, x7, [x0, #16]
        stp x8, x9, [x0, #32]
        stp x10, x11, [x0, #48]
        add x0, x0, #64
        sub x2, x2, #64
        b 1b
    2:
        cmp x2, #8
        b.lo 3f
        user_access ldtr x4, [x1]
        add x1, x1, #8
        str x4, [x0], #8
        sub x2, x2, #8
        b 2b
    3:
        cmp x2, #4
        b.lo 4f
        user_access ldtr w4, [x1]
        add x1, x1, #4
        str w4, [x0], #4
        sub x2, x2, #4
    4:
        cbz x2, user_copy_end
        user_access ldtrb w4, [x1]
        add x1, x1, #1
        strb w4, [x0], #1
        sub x2, x2, #1
        b 4b
    .size user_copy_in, . - user_copy_in

    .type user_copy_end, %function
user_copy_end:
        sub x0, x3, x2
        ret
    .size user_copy_end, . - user_copy_end

    .balign 64
    .globl user_copy_out
    .type user_copy_out, %function
user_copy_out:
        mov x3, x2
    1:
        cmp x2, #64
        b.lo 2f
        ldp x4, x5, [x1]
        ldp x6, x7, [x1, #16]
        ldp x8, x9, [x1, #32]
        ldp x10, x11, [x1, #48]
        add x1, x1, #64
        user_access sttr x4, [x0]
        user_access sttr x5, [x0, #8]
        user_access sttr x6, [x0, #16]
        user_access sttr x7, [x0, #24]
        user_access sttr x8, [x0, #32]
        user_access sttr x9, [x0, #40]
        user_access sttr x10, [x0, #48]
        user_access sttr x11, [x0, #56]
        add x0, x0, #64
        sub x2, x2, #64
        b 1b
    2:
        cmp x2, #8
        b.lo 3f
        ldr x4, [x1], #8
        user_access sttr x4, [x0]
        add x0, x0, #8
        sub x2, x2, #8
        b 2b
    3:
        cbz x2, user_copy_end
        ldrb w4, [x1], #1
        user_access sttrb w4, [x0]
        add x0, x0, #1
        sub x2, x2, #1
        b 3b
    .size user_copy_out, . - user_copy_out
    .popsection

    .pushsection .rodata.user_accesses, "a"
    user_accesses_end:
    .popsection

    .pushsection .rodata.user_copy, "a"
    .balign 8
    .globl USER_COPY
USER_COPY:
    .quad user_accesses, user_accesses_end, user_copy_end
    .popsection
    "#
);

/// The addresses that the copies give of themselves.
#[repr(C)]
struct UserCopy {
    accesses: *const usize,
    accesses_end: *const usize,
    end: usize,
}

// SAFETY: the addresses are of code and read-only data, which never change.
unsafe impl Sync for UserCopy {}

unsafe extern "C" {
    static USER_COPY: UserCopy;
    fn user_copy_in(dst: *mut u8, src: usize, len: usize) -> Copied;
    fn user_copy_out(dst: usize, src: *const u8, len: usize) -> Copied;
}

/// The fault status codes of a translation, access flag or permission fault at any level (Arm ARM
/// DDI 0487, the ISS encoding for an exception from a Data Abort).
const MAPPING_FAULTS: core::ops::RangeInclusive<u32> = 0x4..=0xf;

/// Where the kernel goes on after a data abort of its own at `pc` with the fault status code
/// `status`, or `None` when it is no fault of the copies' accesses to the process's memory.  The
/// copy wants the address of the fault in x1.
pub fn resume(pc: u64, status: u32) -> Option<u64> {
    if !MAPPING_FAULTS.contains(&status) {
        return None;
    }
    // SAFETY: the assembly above puts the table between these two addresses, and nothing writes it.
    let (accesses, end) = unsafe {
        let count = USER_COPY.accesses_end.offset_from_unsigned(USER_COPY.accesses);
        (core::slice::from_raw_parts(USER_COPY.accesses, count), USER_COPY.end)
    };
    accesses.contains(&(pc as usize)).then_some(end as u64)
}

/// Copy `len` bytes from the user address `addr` to the kernel's `dst`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_copy_in(addr: usize, dst: *mut u8, len: usize) -> Copied {
    // SAFETY: the caller's `dst` has room for `len` bytes, and a load from the user's side that is
    // not allowed ends the copy.
    unsafe { user_copy_in(dst, addr, len) }
}

/// Copy `len` bytes from the kernel's `src` to the user address `addr`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_copy_out(addr: usize, src: *const u8, len: usize) -> Copied {
    // SAFETY: the caller's `src` has `len` bytes, and a store to the user's side that is not allowed
    // ends the copy.
    unsafe { user_copy_out(addr, src, len) }
}
