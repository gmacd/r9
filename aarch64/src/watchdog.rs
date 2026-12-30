//! The Raspberry Pi 5 family's watchdog: a countdown in the SoC's power
//! management block that resets the board when it runs out.
//!
//! [`arm_early`] starts it among the kernel's first steps, so a hang anywhere after that resets
//! the board.  [`start`] gives the countdown to the watchdog device, [`port::devwd`], and makes a
//! kernel process that has the device restart it once a second, so it runs out if CPU 0's timer
//! interrupt stops, which ends every sleep, or if no CPU runs processes any more.  Any may run
//! this one, so the watchdog does not tell when only some CPUs have stopped.  A program can take
//! that over, or stop the countdown.  After a panic, the panic handler keeps it from running out,
//! so that the message can be read.
//!
//! Neither does so until [`allow_feeding`] is called.  On a machine whose
//! console could not be brought up it never is, so the board resets, rather
//! than run on where nobody can reach it.
//!
//! The registers are not in a public BCM2712 manual.  They are the BCM2835's,
//! by the names and values that Linux's and TF-A's drivers use.
//!
//! The Pi 4 has the same block, but QEMU's model of it resets the machine as
//! soon as the reset is enabled, so only the Pi 5's is used.

use core::ptr::{read_volatile, write_volatile};
use core::sync::atomic::{AtomicBool, Ordering};

use port::devwd::Countdown;
use port::fdt::DeviceTree;
use port::mem::PhysRange;
use port::once::Once;
#[cfg(not(test))]
use port::println;

use crate::deviceutil::map_device_register;
use crate::io::Mmio;
use crate::vm;

const COMPATIBLE: &str = "brcm,bcm2712-pm";

/// Reset control register, offset 0x1c.
const PM_RSTC: usize = 0x1c;

/// Watchdog register, offset 0x24: the time left, in ticks of 1/65536 s.
const PM_WDOG: usize = 0x24;

/// Every write to these registers must have this in its top byte.
const PM_PASSWORD: u32 = 0x5a00_0000;

/// PM_RSTC bits 5:4: what happens when the countdown runs out.
const PM_RSTC_WRCFG: u32 = 0b11 << 4;

/// PM_RSTC bits 5:4: reset the whole chip.
const PM_RSTC_WRCFG_FULL_RESET: u32 = 0b10 << 4;

const TICKS_PER_SECOND: u32 = 1 << 16;

/// The countdown.  The register's 20 bits hold less than 16 seconds.
const TIMEOUT_SECONDS: u32 = 15;

/// How often the kernel process restarts the countdown.
const FEED_MS: u64 = 1000;

/// The registers, once they are mapped.
static WATCHDOG: Once<Mmio> = Once::new();

/// Whether [`feed`] restarts the countdown.
static FEEDING_ALLOWED: AtomicBool = AtomicBool::new(false);

fn find(dt: &DeviceTree) -> Option<PhysRange> {
    dt.find_compatible_reg(COMPATIBLE, 0)
}

/// The value that starts the countdown again.
fn wdog_value() -> u32 {
    PM_PASSWORD | (TIMEOUT_SECONDS * TICKS_PER_SECOND)
}

/// The value that makes the end of the countdown reset the board, given the
/// register's present value.
fn rstc_value(current: u32) -> u32 {
    PM_PASSWORD | (current & !0xff00_0000 & !PM_RSTC_WRCFG) | PM_RSTC_WRCFG_FULL_RESET
}

/// The value that makes the end of the countdown do nothing, given the
/// register's present value.
fn rstc_off_value(current: u32) -> u32 {
    PM_PASSWORD | (current & !0xff00_0000 & !PM_RSTC_WRCFG)
}

/// Start the countdown, with the MMU still off, if the board has the watchdog.
#[unsafe(no_mangle)]
pub extern "C" fn arm_early(dtb_pa: u64) {
    // SAFETY: the boot code passes the device tree's physical address, and
    // with the MMU off that is its address.
    let Ok(dt) = (unsafe { DeviceTree::from_usize(dtb_pa as usize) }) else {
        return;
    };
    let Some(range) = find(&dt) else {
        return;
    };
    let base = range.start.addr() as usize;
    // SAFETY: the device tree says these registers are here, and nothing else
    // uses them yet.
    unsafe {
        write_volatile((base + PM_WDOG) as *mut u32, wdog_value());
        let rstc = (base + PM_RSTC) as *mut u32;
        write_volatile(rstc, rstc_value(read_volatile(rstc)));
    }
}

/// Map the registers, so that [`feed`] works, and start the countdown again.
pub fn init(dt: &DeviceTree) {
    let Some(range) = find(dt) else {
        return;
    };
    match map_device_register(range, vm::PageSize::Page4K) {
        Ok(regs) => {
            regs.write32(PM_WDOG, wdog_value());
            let _ = WATCHDOG.set(regs);
            println!("watchdog: resets the board after {TIMEOUT_SECONDS} s without the scheduler");
        }
        Err(msg) => println!("watchdog: can't map it, so the board will reset: {msg}"),
    }
}

/// Let [`feed`] work: the console is up, or the machine has none to miss.
pub fn allow_feeding() {
    FEEDING_ALLOWED.store(true, Ordering::Relaxed);
}

/// Keep [`feed`] from working, and return whether it did.  The firmware resets the machine and
/// switches it off by a countdown of its own in the same register, so to feed it then on another
/// CPU would undo that.
pub fn forbid_feeding() -> bool {
    FEEDING_ALLOWED.swap(false, Ordering::Relaxed)
}

/// The watchdog device's countdown, once the registers are mapped.
struct PiCountdown;

impl PiCountdown {
    /// Set what happens at the end of the countdown to what `value` makes of the
    /// control register.
    fn control(&self, value: fn(u32) -> u32) {
        if let Some(regs) = WATCHDOG.get() {
            regs.write32(PM_RSTC, value(regs.read32(PM_RSTC)));
        }
    }
}

impl Countdown for PiCountdown {
    fn start(&self) {
        feed();
        self.control(rstc_value);
    }

    fn restart(&self) {
        feed();
    }

    fn stop(&self) {
        self.control(rstc_off_value);
    }
}

/// Start the countdown again, if [`allow_feeding`] has been called.
pub fn feed() {
    if FEEDING_ALLOWED.load(Ordering::Relaxed)
        && let Some(regs) = WATCHDOG.get()
    {
        regs.write32(PM_WDOG, wdog_value());
    }
}

/// Hand the countdown to the watchdog device, and make the kernel process that
/// keeps it alive.
pub fn start() {
    if WATCHDOG.get().is_some() {
        port::devwd::WATCHDOG.register(&PiCountdown);
        port::proc::kproc("watchdog", feed_forever, 0);
    }
}

fn feed_forever(_arg: usize) {
    loop {
        port::devwd::WATCHDOG.keep_alive();
        port::sleep::sleep_ms_uninterrupted(FEED_MS);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sync::atomic::AtomicU32;
    use port::mem::VirtRange;

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn only_the_pi_5_family_has_it() {
        let pi500 = DeviceTree::new(include_bytes!("../lib/bcm2712-rpi-500.dtb")).unwrap();
        assert_eq!(find(&pi500).unwrap().start.addr(), 0x10_7d20_0000);
        let pi4 = DeviceTree::new(include_bytes!("../lib/bcm2711-rpi-4-b.dtb")).unwrap();
        assert!(find(&pi4).is_none());
    }

    #[test]
    fn it_is_not_fed_until_that_is_allowed() {
        static WORDS: [AtomicU32; 16] = [const { AtomicU32::new(0) }; 16];
        let range = VirtRange::with_len(WORDS.as_ptr().expose_provenance(), size_of_val(&WORDS));
        // SAFETY: the memory is never freed, and is aligned for 32-bit access.
        let regs = unsafe { Mmio::new(range) };
        assert!(WATCHDOG.set(regs).is_ok());
        feed();
        assert_eq!(regs.read32(PM_WDOG), 0);
        allow_feeding();
        feed();
        assert_eq!(regs.read32(PM_WDOG), wdog_value());
        assert!(forbid_feeding() && !forbid_feeding());
        regs.write32(PM_WDOG, 0);
        feed();
        assert_eq!(regs.read32(PM_WDOG), 0);
        allow_feeding();

        PiCountdown.start();
        assert_eq!(regs.read32(PM_RSTC), 0x5a00_0020);
        PiCountdown.stop();
        assert_eq!(regs.read32(PM_RSTC), 0x5a00_0000);
    }

    #[test]
    fn register_values() {
        assert_eq!(wdog_value(), 0x5a0f_0000);
        // The countdown fits in the register's 20 bits.
        assert_eq!(wdog_value() & 0x00f0_0000, 0);
        // The password replaces what is read, and other bits are kept.
        assert_eq!(rstc_value(0x0000_0102), 0x5a00_0122);
        assert_eq!(rstc_value(0xff00_0132), 0x5a00_0122);
        assert_eq!(rstc_off_value(0xff00_0132), 0x5a00_0102);
    }
}
