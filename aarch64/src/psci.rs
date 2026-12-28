//! Resetting the machine through PSCI, the Arm Power State Coordination
//! Interface (Arm DEN 0022), which the firmware provides.

use core::arch::asm;

use port::Result;
use port::fdt::DeviceTree;
use port::once::Once;

/// The device tree nodes of the PSCI versions that have SYSTEM_RESET.
const COMPATIBLE: [&str; 2] = ["arm,psci-0.2", "arm,psci-1.0"];

/// The function ID of SYSTEM_RESET.
const SYSTEM_RESET: u64 = 0x8400_0009;

/// The instruction that calls the firmware.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Conduit {
    Smc,
    Hvc,
}

static CONDUIT: Once<Conduit> = Once::new();

/// Find out how to call PSCI.  A machine without it, such as the Raspberry
/// Pi 4, can't be reset.
pub fn init(dt: &DeviceTree) {
    if let Some(conduit) = find_conduit(dt) {
        let _ = CONDUIT.set(conduit);
    }
}

fn find_conduit(dt: &DeviceTree) -> Option<Conduit> {
    let node = COMPATIBLE.iter().find_map(|comp| dt.find_compatible(comp).next())?;
    match dt.property_value_bytes(&dt.property(&node, "method")?)? {
        b"smc\0" => Some(Conduit::Smc),
        b"hvc\0" => Some(Conduit::Hvc),
        _ => None,
    }
}

/// Whether [`system_reset`] has a PSCI to call.
pub fn present() -> bool {
    CONDUIT.get().is_some()
}

/// Reset the machine.  Returns only if that fails.
pub fn system_reset() -> Result<()> {
    let conduit = CONDUIT.get().ok_or("no psci")?;
    // SAFETY: the device tree says the firmware takes PSCI calls this way.
    // SYSTEM_RESET has no arguments, and a call follows the SMC calling
    // convention, which keeps to the registers a C function may change.
    // The assembler takes `smc` only for targets with EL3, so it is encoded
    // here: `.inst 0xd4000003` is `smc #0` (Arm ARM DDI 0487, C6.2, SMC).
    unsafe {
        match conduit {
            Conduit::Smc => {
                asm!(".inst 0xd4000003", inout("x0") SYSTEM_RESET => _, clobber_abi("C"), options(nostack))
            }
            Conduit::Hvc => {
                asm!("hvc #0", inout("x0") SYSTEM_RESET => _, clobber_abi("C"), options(nostack))
            }
        }
    }
    Err("psci returned from a reset")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn conduit_comes_from_the_device_tree() {
        let pi500 = DeviceTree::new(include_bytes!("../lib/bcm2712-rpi-500.dtb")).unwrap();
        assert_eq!(find_conduit(&pi500), Some(Conduit::Smc));
        let pi4 = DeviceTree::new(include_bytes!("../lib/bcm2711-rpi-4-b.dtb")).unwrap();
        assert_eq!(find_conduit(&pi4), None);
    }
}
