//! This kernel's machine interface.  Interrupts are not wired up yet, so
//! these stubs report interrupts as disabled and do nothing.  One CPU runs,
//! so the CPU number is 0.

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_splhi() -> bool {
    false
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_splx(_enabled: bool) {}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_islo() -> bool {
    false
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_cpu_id() -> usize {
    0
}
