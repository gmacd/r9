//! The EL1 virtual timer: a periodic tick and a monotonic clock.
//!
//! The tick handler adds one period to the compare value rather than the
//! period to the counter, so the tick rate does not drift with interrupt
//! latency.  The monotonic clock is read from the counter, which never runs
//! backwards.
//!
//! The registers are in the Arm ARM, DDI 0487 M.d, D24.10: CNTFRQ_EL0
//! (D24.10.1), CNTVCT_EL0 (D24.10.26), CNTV_CTL_EL0 (D24.10.28), and
//! CNTV_CVAL_EL0 (D24.10.29).  The EL2 timer controls are set by the boot
//! code in `l.S`.

use core::arch::asm;
use core::hint::spin_loop;
use core::sync::atomic::{AtomicU64, Ordering};

use port::Result;
use port::fdt::DeviceTree;
use port::println;

use crate::gic;

/// Ticks per second.  A multiple of 60, so a 60 Hz display can take every
/// second tick.
pub const HZ: u64 = 120;

/// The virtual timer is the third entry of the `arm,armv8-timer` node's
/// `interrupts` property, after the secure and non-secure physical timers.
const VIRTUAL_TIMER_ENTRY: usize = 2;

/// Bit 0 of CNTV_CTL_EL0 raises the timer's interrupt when the count reaches
/// the compare value.
const CTL_ENABLE: u64 = 1;

/// The number of ticks the self-test waits for.  At `HZ` ticks per second
/// this is 100 ms.
const SELFTEST_TICKS: u64 = 12;

/// How long the self-test waits for the ticks, in nanoseconds, before
/// failing.
const SELFTEST_SPIN_BUDGET: u64 = 5_000_000_000;

static FREQ: AtomicU64 = AtomicU64::new(0);
static PERIOD: AtomicU64 = AtomicU64::new(0);
static TICKS: AtomicU64 = AtomicU64::new(0);

/// The virtual count, CNTVCT_EL0.
fn counter() -> u64 {
    let value: u64;
    unsafe {
        asm!("mrs {value}, cntvct_el0", value = out(reg) value, options(nomem, nostack, preserves_flags));
    }
    value
}

/// The virtual count, read after every instruction before this one is done.
/// Without the barrier the count may be read early, and a wait that follows a
/// device access would start before it.
fn counter_in_order() -> u64 {
    let value: u64;
    // SAFETY: reading the count has no side effects, and the barrier only orders
    // instructions.
    unsafe {
        asm!("isb", "mrs {value}, cntvct_el0", value = out(reg) value, options(nostack, preserves_flags));
    }
    value
}

/// The counter frequency, CNTFRQ_EL0.
fn frequency() -> u64 {
    let value: u64;
    unsafe {
        asm!("mrs {value}, cntfrq_el0", value = out(reg) value, options(nomem, nostack, preserves_flags));
    }
    value
}

/// The virtual timer's compare value, CNTV_CVAL_EL0.
fn read_compare() -> u64 {
    let value: u64;
    unsafe {
        asm!("mrs {value}, cntv_cval_el0", value = out(reg) value, options(nomem, nostack, preserves_flags));
    }
    value
}

/// Set the virtual timer's compare value, CNTV_CVAL_EL0.
fn write_compare(value: u64) {
    unsafe {
        asm!("msr cntv_cval_el0, {value}", value = in(reg) value, options(nomem, nostack, preserves_flags));
    }
}

/// The virtual timer's control, CNTV_CTL_EL0.
fn write_control(value: u64) {
    unsafe {
        asm!("msr cntv_ctl_el0, {value}", value = in(reg) value, options(nomem, nostack, preserves_flags));
    }
}

/// Counter ticks in one tick period.
fn tick_period(freq: u64) -> u64 {
    freq / HZ
}

/// Counter ticks to nanoseconds.  Scaling the whole seconds separately from
/// the remainder keeps both products small, so the result overflows only
/// after hundreds of years of uptime, where a single
/// `counter * 1_000_000_000` would overflow within minutes.
fn counter_to_ns(counter: u64, freq: u64) -> u64 {
    (counter / freq) * 1_000_000_000 + (counter % freq) * 1_000_000_000 / freq
}

/// The next compare value: the current one plus one period.
fn next_compare(compare: u64, period: u64) -> u64 {
    compare + period
}

/// Add one period to the compare value, count the tick, drive the sleep
/// hook so timed sleeps end at their deadline, and count the tick against
/// this CPU's slice in its [`Mach`](port::mach::Mach), marking a reschedule
/// due once the running process has used a
/// [`SLICE_TICKS`](port::proc::SLICE_TICKS)-tick slice.  The mark is all the
/// handler does about preemption: the IRQ return path calls
/// [`preempt_check`](port::proc::preempt_check), which reads it after the
/// handlers have run and the interrupt is ended at the GIC.
fn tick_handler(_id: usize) {
    let compare = next_compare(read_compare(), PERIOD.load(Ordering::Relaxed));
    write_compare(compare);
    TICKS.fetch_add(1, Ordering::Relaxed);
    port::sleep::timer_tick();
    let mach = port::mach::mach();
    let used = mach.slice_ticks.fetch_add(1, Ordering::Relaxed) + 1;
    if used >= port::proc::SLICE_TICKS {
        mach.preempt_due.store(true, Ordering::Relaxed);
    }
}

/// The number of ticks since [`init`].
pub fn ticks() -> u64 {
    TICKS.load(Ordering::Relaxed)
}

/// Nanoseconds since boot, read from the counter.  [`init`] must have run
/// first.
pub fn monotonic_ns() -> u64 {
    counter_to_ns(counter(), FREQ.load(Ordering::Relaxed))
}

#[cfg(not(test))]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_monotonic_ns() -> u64 {
    monotonic_ns()
}

#[cfg(test)]
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_monotonic_ns() -> u64 {
    0
}

/// Waits until a condition is true, for some nanoseconds at most, and returns
/// whether it became so.  This is [`wait_for`], or a test's own.
pub type Wait<'a> = dyn Fn(u64, &mut dyn FnMut() -> bool) -> bool + 'a;

/// The counter's frequency, an error if firmware didn't set the register.
pub fn checked_frequency() -> Result<u64> {
    match frequency() {
        0 => Err("timer frequency is zero"),
        freq => Ok(freq),
    }
}

/// Whether `limit_ns` nanoseconds lie between two readings of the counter.
fn has_passed(start: u64, now: u64, freq: u64, limit_ns: u64) -> bool {
    counter_to_ns(now.wrapping_sub(start), freq) >= limit_ns
}

/// Wait until `done` gives true, for `limit_ns` nanoseconds at most.  Returns
/// whether it did.  This works before [`init`], but [`checked_frequency`] must
/// give no error.
pub fn wait_for(limit_ns: u64, done: &mut dyn FnMut() -> bool) -> bool {
    let freq = frequency();
    let start = counter_in_order();
    loop {
        if done() {
            return true;
        }
        if has_passed(start, counter_in_order(), freq, limit_ns) {
            return false;
        }
        spin_loop();
    }
}

/// The length of one tick period in nanoseconds.  [`init`] must have run
/// first.
pub fn tick_period_ns() -> u64 {
    counter_to_ns(PERIOD.load(Ordering::Relaxed), FREQ.load(Ordering::Relaxed))
}

/// Read the counter frequency, register the tick handler with the GIC, and
/// arm the first tick.  The ticks need IRQ unmasked to arrive.
///
/// The `arm,armv8-timer` node's `interrupts` property holds four entries of
/// three cells each: the secure physical, non-secure physical, virtual and
/// hypervisor timer interrupts.  The third entry is the virtual timer's, and
/// its number cell is a PPI number: GIC interrupt ID 16 plus the number.
pub fn init(dt: &DeviceTree) -> Result<()> {
    let node = dt.find_compatible("arm,armv8-timer").next().ok_or("can't find timer")?;
    let intid = gic::intid_from_dt(dt, node, VIRTUAL_TIMER_ENTRY)?;

    let freq = checked_frequency()?;
    let period = tick_period(freq);
    FREQ.store(freq, Ordering::Relaxed);
    PERIOD.store(period, Ordering::Relaxed);

    write_control(0);
    gic::enable(intid, tick_handler);
    write_compare(counter() + period);
    write_control(CTL_ENABLE);

    Ok(())
}

/// Wait for the tick count to advance by [`SELFTEST_TICKS`] and check against
/// the counter that this took between 90 and 200 ms.  The ticks need IRQ
/// unmasked to arrive.
pub fn selftest() {
    let start_ticks = ticks();
    let start_ns = monotonic_ns();

    while ticks().wrapping_sub(start_ticks) < SELFTEST_TICKS {
        if monotonic_ns().wrapping_sub(start_ns) > SELFTEST_SPIN_BUDGET {
            break;
        }
        spin_loop();
    }

    let elapsed_ns = monotonic_ns().wrapping_sub(start_ns);
    assert!(
        (90_000_000..=200_000_000).contains(&elapsed_ns),
        "timer self-test: {SELFTEST_TICKS} ticks took {elapsed_ns} ns, expected 90000000-200000000 ns"
    );

    println!("timer: self-test ok");
}

#[cfg(test)]
mod tests {
    use super::*;

    const QEMU_FREQ: u64 = 62_500_000;

    #[test]
    fn tick_period_is_the_frequency_over_hz() {
        assert_eq!(tick_period(QEMU_FREQ), 520_833);
        assert_eq!(tick_period(1_000_000_000), 8_333_333);
        assert_eq!(HZ * tick_period(QEMU_FREQ), 62_499_960);
    }

    #[test]
    fn the_compare_value_advances_one_period_per_tick() {
        let period = tick_period(QEMU_FREQ);
        let first = next_compare(1_000_000, period);
        assert_eq!(first, 1_520_833);
        assert_eq!(first + 11 * period, 1_000_000 + 12 * period);
    }

    #[test]
    fn counter_to_ns_is_exact() {
        assert_eq!(counter_to_ns(0, QEMU_FREQ), 0);
        assert_eq!(counter_to_ns(QEMU_FREQ, QEMU_FREQ), 1_000_000_000);
        assert_eq!(counter_to_ns(QEMU_FREQ + QEMU_FREQ / 2, QEMU_FREQ), 1_500_000_000);
        assert_eq!(counter_to_ns(12 * tick_period(QEMU_FREQ), QEMU_FREQ), 99_999_936);
    }

    #[test]
    fn a_wait_lasts_its_limit() {
        const PI_FREQ: u64 = 54_000_000;
        assert!(!has_passed(1000, 1000 + 5399, PI_FREQ, 100_000));
        assert!(has_passed(1000, 1000 + 5400, PI_FREQ, 100_000));
        assert!(has_passed(1000, 1000, PI_FREQ, 0));
        assert!(!has_passed(u64::MAX, 5398, PI_FREQ, 100_000));
        assert!(has_passed(u64::MAX, 5399, PI_FREQ, 100_000));
    }

    #[test]
    fn counter_to_ns_does_not_overflow_soon() {
        let hundred_years = 100 * 365 * 24 * 60 * 60 * QEMU_FREQ;
        assert_eq!(
            counter_to_ns(hundred_years, QEMU_FREQ),
            100 * 365 * 24 * 60 * 60 * 1_000_000_000
        );
    }
}
