//! The real-time clock of QEMU's `virt`, Arm's PL031, which is read once at boot to set
//! the time of the console's device.  Neither board has one.

use port::fdt::DeviceTree;
use port::println;

use crate::deviceutil::map_device_register;
use crate::vm::PageSize;

/// The data register: the seconds since the epoch.
const RTCDR: usize = 0x000;

/// Set the time from the clock, if there is one.
pub fn init(dt: &DeviceTree) {
    let Some(range) = dt.find_compatible_reg("arm,pl031", 0) else {
        return;
    };
    let clock = match map_device_register(range, PageSize::Page4K) {
        Ok(clock) => clock,
        Err(err) => {
            println!("rtc: {err}");
            return;
        }
    };
    let seconds = clock.read32(RTCDR);
    match port::cons::set_time(seconds.into()) {
        Ok(()) => println!("rtc: {seconds}"),
        Err(err) => println!("rtc: {err}"),
    }
}
