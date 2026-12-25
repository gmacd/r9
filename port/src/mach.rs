//! Per-CPU state: one [`Mach`] per CPU, in a static array reached through
//! [`mach`].

use crate::arch::cpu_id;

/// The greatest number of CPUs the kernel tracks.
pub const MAX_CPUS: usize = 4;

/// One CPU's state.  The CPU number is fixed when the array is built, so it
/// is a plain field.  Fields that change later will be atomics: they are
/// sound without `unsafe`, and correct whether or not interrupts are masked
/// around an access.
pub struct Mach {
    /// This CPU's number, in `0..MAX_CPUS`.
    pub cpu: usize,
}

/// One [`Mach`] per CPU, each holding its own number.
static MACHES: [Mach; MAX_CPUS] =
    [Mach { cpu: 0 }, Mach { cpu: 1 }, Mach { cpu: 2 }, Mach { cpu: 3 }];

/// This CPU's [`Mach`], found through the machine interface's CPU number.
pub fn mach() -> &'static Mach {
    &MACHES[cpu_id()]
}

/// The address of the first [`Mach`].  aarch64 keeps a pointer to this CPU's
/// [`Mach`] in TPIDR_EL1 and finds the CPU's number from the offset of that
/// pointer into the array.
pub fn base() -> usize {
    core::ptr::addr_of!(MACHES) as usize
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::set_test_cpu_id;

    /// `mach` returns the [`Mach`] of the CPU number the machine interface
    /// reports, and the same one each time.
    #[test]
    fn mach_is_the_cpus_own() {
        set_test_cpu_id(0);
        let first = mach();
        assert_eq!(first.cpu, 0);
        assert!(core::ptr::eq(first, mach()));

        set_test_cpu_id(MAX_CPUS - 1);
        let last = mach();
        assert_eq!(last.cpu, MAX_CPUS - 1);
        assert!(core::ptr::eq(last, mach()));
        assert!(!core::ptr::eq(first, last));
    }

    /// The array holds `MAX_CPUS` [`Mach`]s, each with its own number.
    #[test]
    fn array_holds_one_mach_per_cpu() {
        assert_eq!(MACHES.len(), MAX_CPUS);
        for (idx, mach) in MACHES.iter().enumerate() {
            assert_eq!(mach.cpu, idx);
        }
        assert_eq!(base(), core::ptr::addr_of!(MACHES[0]) as usize);
    }

    /// A CPU number outside the array panics rather than reading another
    /// CPU's state.
    #[test]
    #[should_panic]
    fn cpu_number_beyond_the_array_panics() {
        set_test_cpu_id(MAX_CPUS);
        let _ = mach();
    }
}
