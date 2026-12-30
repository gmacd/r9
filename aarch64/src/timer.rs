//! The EL1 virtual timer: a periodic tick and a monotonic clock.
//!
//! The tick handler adds whole periods to the compare value rather than the
//! period to the counter, so the tick rate does not drift with interrupt
//! latency.  All ticks that fall due while interrupts are masked, the machine is
//! stalled or the handler runs are taken as one.  Taken one after another they could keep a CPU
//! from ever leaving the interrupt: with fewer CPUs than QEMU emulates, the host may take longer
//! than a period to run the one that has a lock.
//! The monotonic clock is read from the counter, which never runs backwards.
//!
//! The registers are in the Arm ARM, DDI 0487 M.d, D24.10: CNTFRQ_EL0
//! (D24.10.1), CNTVCT_EL0 (D24.10.26), CNTV_CTL_EL0 (D24.10.28), and
//! CNTV_CVAL_EL0 (D24.10.29).  The EL2 timer controls are set by the boot
//! code in `l.S`.

use core::arch::asm;
use core::hint::spin_loop;
use core::sync::atomic::{AtomicU64, Ordering};

use port::Result;
use port::arch::cpu_id;
use port::fdt::DeviceTree;
use port::mach::MAX_CPUS;
use port::println;

use crate::deviceutil::complete_accesses;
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

/// The number of ticks the self-test waits for.
const SELFTEST_TICKS: u64 = 12;

/// The `max_overdue` of [`selftest`], which does nothing between two looks.
const SELFTEST_OVERDUE_LOOKS: u64 = 10_000_000;

static FREQ: AtomicU64 = AtomicU64::new(0);
static PERIOD: AtomicU64 = AtomicU64::new(0);

/// The periods for which each CPU has taken a tick.
static TICKS: [AtomicU64; MAX_CPUS] = [const { AtomicU64::new(0) }; MAX_CPUS];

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
pub fn counter_in_order() -> u64 {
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

/// Set the virtual timer's compare value, CNTV_CVAL_EL0.  The barrier has the timer know it before
/// the interrupt is ended, or the tick that was just taken could come again.
fn write_compare(value: u64) {
    unsafe {
        asm!("msr cntv_cval_el0, {value}", "isb", value = in(reg) value, options(nostack, preserves_flags));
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

/// How many periods lie between the compare value of the tick that is taken at `now` and the
/// next: as many as it takes for that to be ahead of `now`, which is none if the tick isn't due.
fn periods_due(compare: u64, now: u64, period: u64) -> u64 {
    now.checked_sub(compare).map_or(0, |late| late / period + 1)
}

/// On CPU 0 drive the sleep hook so timed sleeps end at their deadline, then
/// move the compare value on and count the periods, and count one tick against
/// this CPU's slice in its [`Mach`](port::mach::Mach), marking a reschedule
/// due once the running process has used a
/// [`SLICE_TICKS`](port::proc::SLICE_TICKS)-tick slice.  The mark is all the
/// handler does about preemption: the IRQ return path calls
/// [`preempt_check`](port::proc::preempt_check), which reads it after the
/// handlers have run and the interrupt is ended at the GIC.
fn tick_handler(_id: usize) {
    let cpu = cpu_id();
    if cpu == 0 {
        port::sleep::timer_tick();
    }
    let (compare, period) = (read_compare(), PERIOD.load(Ordering::Relaxed));
    let periods = periods_due(compare, counter_in_order(), period);
    if periods == 0 {
        return;
    }
    write_compare(compare + periods * period);
    TICKS[cpu].fetch_add(periods, Ordering::Relaxed);
    let mach = port::mach::mach();
    let used = mach.slice_ticks.fetch_add(1, Ordering::Relaxed) + 1;
    if used >= port::proc::SLICE_TICKS {
        mach.preempt_due.store(true, Ordering::Relaxed);
    }
}

/// The number of periods for which this CPU has taken a tick.  Interrupts must be masked.
fn ticks() -> u64 {
    TICKS[cpu_id()].load(Ordering::Relaxed)
}

/// Nanoseconds since boot, read from the counter, or 0 before [`init`].
pub fn monotonic_ns() -> u64 {
    match FREQ.load(Ordering::Relaxed) {
        0 => 0,
        freq => counter_to_ns(counter(), freq),
    }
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

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_counter() -> u64 {
    counter()
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_counter_to_ns(steps: u64) -> u64 {
    match FREQ.load(Ordering::Relaxed) {
        0 => 0,
        freq => counter_to_ns(steps, freq),
    }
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
/// have this CPU tick.  The ticks need IRQ unmasked to arrive.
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
    init_cpu();

    Ok(())
}

/// Arm the first tick of this CPU, whose timer is its own.  [`init`] must have run, on any CPU.
pub fn init_cpu() {
    write_control(0);
    write_compare(counter() + PERIOD.load(Ordering::Relaxed));
    write_control(CTL_ENABLE);
}

/// The timer's state at one moment, with no tick between the readings.
#[derive(Clone, Copy)]
struct Snapshot {
    /// The count before the other readings.
    before: u64,
    ticks: u64,
    compare: u64,
    /// The count after the other readings.
    after: u64,
}

impl Snapshot {
    /// Read the timer with IRQ masked.
    fn take() -> Self {
        let status = port::arch::splhi();
        let before = counter_in_order();
        let ticks = ticks();
        let compare = read_compare();
        let after = counter_in_order();
        port::arch::splx(status);
        Self { before, ticks, compare, after }
    }

    /// Whether the next tick is due but not yet taken.
    fn is_overdue(&self) -> bool {
        self.after >= self.compare
    }

    /// Check this snapshot against an earlier one: the count has not gone
    /// backwards, the compare value has moved exactly one period per tick, and
    /// the last tick was not taken before it was due.
    fn check_since(&self, earlier: &Self, period: u64) -> Result<()> {
        if self.before < earlier.after || self.after < self.before {
            return Err("the counter went backwards");
        }
        let ticks = self.ticks.wrapping_sub(earlier.ticks);
        if self.compare.wrapping_sub(earlier.compare) != ticks.wrapping_mul(period) {
            return Err("the compare value did not move one period per tick");
        }
        if self.before < self.compare.wrapping_sub(period) {
            return Err("a tick came before it was due");
        }
        Ok(())
    }
}

/// Check that this CPU's count is not behind the latest that any has had in this check.  The
/// barrier has the latest be known before the count is read, and the release store that made it
/// known pairs with the acquire load.
pub fn check_count_is_shared() {
    static LATEST: AtomicU64 = AtomicU64::new(0);
    let latest = LATEST.load(Ordering::Acquire);
    complete_accesses();
    let count = counter_in_order();
    let cpu = cpu_id();
    assert!(count >= latest, "timer self-test: cpu {cpu} counts {count} after another's {latest}");
    LATEST.fetch_max(count, Ordering::Release);
}

/// Check the ticks of the only CPU that runs yet.
pub fn selftest() {
    check_ticks(SELFTEST_OVERDUE_LOOKS, spin_loop);
    println!("timer: self-test ok");
}

/// Wait for [`SELFTEST_TICKS`] ticks of this CPU, checking every [`Snapshot`] against the
/// one before and that the monotonic clock does not go backwards, and calling
/// `meanwhile` in between.  A tick that is found overdue `max_overdue` times in a row
/// fails the test.  That counts looks rather than time, so it is not used up while the
/// machine is stalled.  The ticks need IRQ unmasked to arrive.
pub fn check_ticks(max_overdue: u64, mut meanwhile: impl FnMut()) {
    let cpu = cpu_id();
    let period = tick_period(frequency());
    let start = Snapshot::take();
    let mut last = start;
    let mut last_ns = monotonic_ns();
    let mut overdue_looks = 0;

    while last.ticks.wrapping_sub(start.ticks) < SELFTEST_TICKS {
        meanwhile();
        let now = Snapshot::take();
        if let Err(err) = now.check_since(&last, period) {
            panic!("timer self-test: cpu {cpu}: {err}");
        }
        let now_ns = monotonic_ns();
        assert!(
            now_ns >= last_ns,
            "timer self-test: cpu {cpu}: the clock went from {last_ns} to {now_ns} ns"
        );

        if now.ticks != last.ticks {
            overdue_looks = 0;
        } else if now.is_overdue() {
            overdue_looks += 1;
        }
        assert!(
            overdue_looks < max_overdue,
            "timer self-test: cpu {cpu}: tick {} of {SELFTEST_TICKS} never came",
            now.ticks.wrapping_sub(start.ticks) + 1
        );
        last = now;
        last_ns = now_ns;
    }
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

    /// Ticks that were missed are taken as one, and the next is in step with those before.
    #[test]
    fn the_next_tick_is_the_first_that_is_ahead() {
        for (now, periods) in [(1000, 1), (1099, 1), (1100, 2), (1101, 2), (9950, 90)] {
            assert_eq!(periods_due(1000, now, 100), periods, "at {now}");
            let next = 1000 + periods * 100;
            assert!(next > now && next - now <= 100, "at {now}");
        }
        assert_eq!(periods_due(1000, 999, 100), 0, "it is not due");
    }

    #[test]
    fn counter_to_ns_is_exact() {
        assert_eq!(counter_to_ns(0, QEMU_FREQ), 0);
        assert_eq!(counter_to_ns(QEMU_FREQ, QEMU_FREQ), 1_000_000_000);
        assert_eq!(counter_to_ns(QEMU_FREQ + QEMU_FREQ / 2, QEMU_FREQ), 1_500_000_000);
        assert_eq!(counter_to_ns(12 * tick_period(QEMU_FREQ), QEMU_FREQ), 99_999_936);
    }

    #[test]
    fn overdue_ticks_pass_the_self_test() {
        let start = Snapshot { before: 1000, ticks: 5, compare: 1090, after: 1001 };
        let stalled = Snapshot { before: 9000, ticks: 5, compare: 1090, after: 9001 };
        let caught_up = Snapshot { before: 9002, ticks: 85, compare: 9090, after: 9003 };
        assert!(!start.is_overdue());
        assert!(stalled.is_overdue());
        assert!(stalled.check_since(&start, 100).is_ok());
        assert!(caught_up.check_since(&stalled, 100).is_ok());
        assert!(!caught_up.is_overdue());
    }

    #[test]
    fn a_faulty_timer_fails_the_self_test() {
        let start = Snapshot { before: 1000, ticks: 5, compare: 1090, after: 1001 };
        let half_a_period = Snapshot { before: 1100, ticks: 6, compare: 1140, after: 1101 };
        let not_rearmed = Snapshot { before: 1100, ticks: 6, compare: 1090, after: 1101 };
        let early = Snapshot { before: 1080, ticks: 6, compare: 1190, after: 1081 };
        let backwards = Snapshot { before: 999, ticks: 5, compare: 1090, after: 1002 };
        for faulty in [half_a_period, not_rearmed, early, backwards] {
            assert!(faulty.check_since(&start, 100).is_err());
        }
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
