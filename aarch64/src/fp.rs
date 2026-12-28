//! The floating-point and vector registers of user programs: Advanced SIMD of Armv8.0,
//! which every machine r9 runs on has.
//!
//! The kernel is built without these registers, so they hold the running program's
//! values all the time it is in the kernel, and only a switch to another program or a
//! note has to save them.  Only this file names them.

use core::arch::naked_asm;

use port::arch::FpState;

/// Where the control and status registers are in an [`FpState`], after the vectors.
const CONTROL: usize = 32 * 16;

const _: () = assert!(size_of::<FpState>() == CONTROL + 16);

/// Copy the registers to `state`.
///
/// # Safety
/// `state` must be writable.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fp_save(state: *mut FpState) {
    // SAFETY: as the function's safety comment says.
    unsafe { save(state) };
}

#[unsafe(naked)]
unsafe extern "C" fn save(_state: *mut FpState) {
    naked_asm!(
        ".arch_extension simd",
        "stp q0, q1, [x0]",
        "stp q2, q3, [x0, #32]",
        "stp q4, q5, [x0, #64]",
        "stp q6, q7, [x0, #96]",
        "stp q8, q9, [x0, #128]",
        "stp q10, q11, [x0, #160]",
        "stp q12, q13, [x0, #192]",
        "stp q14, q15, [x0, #224]",
        "stp q16, q17, [x0, #256]",
        "stp q18, q19, [x0, #288]",
        "stp q20, q21, [x0, #320]",
        "stp q22, q23, [x0, #352]",
        "stp q24, q25, [x0, #384]",
        "stp q26, q27, [x0, #416]",
        "stp q28, q29, [x0, #448]",
        "stp q30, q31, [x0, #480]",
        "mrs x1, fpcr",
        "mrs x2, fpsr",
        "add x0, x0, #{control}",
        "stp x1, x2, [x0]",
        "ret",
        control = const CONTROL,
    );
}

/// Load the registers from `state`.
///
/// # Safety
/// `state` must be readable, and the registers must hold nothing that is needed.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fp_load(state: *const FpState) {
    // SAFETY: as the function's safety comment says.
    unsafe { load(state) };
}

#[unsafe(naked)]
unsafe extern "C" fn load(_state: *const FpState) {
    naked_asm!(
        ".arch_extension simd",
        "ldp q0, q1, [x0]",
        "ldp q2, q3, [x0, #32]",
        "ldp q4, q5, [x0, #64]",
        "ldp q6, q7, [x0, #96]",
        "ldp q8, q9, [x0, #128]",
        "ldp q10, q11, [x0, #160]",
        "ldp q12, q13, [x0, #192]",
        "ldp q14, q15, [x0, #224]",
        "ldp q16, q17, [x0, #256]",
        "ldp q18, q19, [x0, #288]",
        "ldp q20, q21, [x0, #320]",
        "ldp q22, q23, [x0, #352]",
        "ldp q24, q25, [x0, #384]",
        "ldp q26, q27, [x0, #416]",
        "ldp q28, q29, [x0, #448]",
        "ldp q30, q31, [x0, #480]",
        "add x0, x0, #{control}",
        "ldp x1, x2, [x0]",
        "msr fpcr, x1",
        "msr fpsr, x2",
        "ret",
        control = const CONTROL,
    );
}
