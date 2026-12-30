//! Resetting the machine, switching it off and starting its CPUs through PSCI, the Arm Power State
//! Coordination Interface (Arm DEN 0022), which the firmware provides.

use core::arch::asm;

use port::Result;
use port::fdt::DeviceTree;
use port::mem::PhysAddr;
use port::once::Once;

/// The device tree nodes of the PSCI versions that have SYSTEM_RESET and SYSTEM_OFF, and fixed
/// function IDs.
const COMPATIBLE: [&str; 2] = ["arm,psci-0.2", "arm,psci-1.0"];

/// The function ID of SYSTEM_OFF.
const SYSTEM_OFF: u64 = 0x8400_0008;

/// The function ID of SYSTEM_RESET.
const SYSTEM_RESET: u64 = 0x8400_0009;

/// The function ID of CPU_ON, the version with 64-bit arguments.
const CPU_ON: u64 = 0xc400_0003;

/// The instruction that calls the firmware.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Conduit {
    Smc,
    Hvc,
}

static CONDUIT: Once<Conduit> = Once::new();

/// Find out how to call PSCI.  A machine without it, such as the Raspberry
/// Pi 4, can't be reset or switched off.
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

/// Whether [`system_reset`] and [`system_off`] have a PSCI to call.
pub fn present() -> bool {
    CONDUIT.get().is_some()
}

/// Reset the machine.  Returns only if that fails.
pub fn system_reset() -> Result<()> {
    call(SYSTEM_RESET, [0; 3])?;
    Err("psci returned from a reset")
}

/// Switch the machine off.  Returns only if that fails.
pub fn system_off() -> Result<()> {
    call(SYSTEM_OFF, [0; 3])?;
    Err("psci returned from switching off")
}

/// Have the firmware start the CPU with `affinity`, as MPIDR_EL1 shows it, at `entry`, with
/// its MMU and caches off.  This returns before the CPU is there (DEN 0022F.b, 5.6.2).
pub fn cpu_on(affinity: u64, entry: PhysAddr) -> Result<()> {
    cpu_on_result(call(CPU_ON, [affinity, entry.addr(), 0])?)
}

/// What the firmware's answer to CPU_ON means (DEN 0022F.b, 5.2.2 and 5.6.2).
fn cpu_on_result(code: i64) -> Result<()> {
    match code {
        0 => Ok(()),
        -2 => Err("psci knows no such cpu"),
        -3 => Err("psci denies it"),
        -4 => Err("psci says it is on already"),
        -5 => Err("psci is starting it already"),
        -6 => Err("psci can't power it up"),
        -9 => Err("psci can't start it there"),
        _ => Err("psci failed"),
    }
}

/// Call the PSCI function `function`, and return its answer.
fn call(function: u64, args: [u64; 3]) -> Result<i64> {
    let conduit = CONDUIT.get().ok_or("no psci")?;
    let mut result = function;
    let [x1, x2, x3] = args;
    // SAFETY: the device tree says the firmware takes PSCI calls this way, and a
    // call follows the SMC calling convention, which keeps to the registers a C
    // function may change.
    // The assembler takes `smc` only for targets with EL3, so it is encoded
    // here: `.inst 0xd4000003` is `smc #0` (Arm ARM DDI 0487, C6.2, SMC).
    unsafe {
        match conduit {
            Conduit::Smc => {
                asm!(".inst 0xd4000003", inout("x0") result, inout("x1") x1 => _,
                    inout("x2") x2 => _, inout("x3") x3 => _, clobber_abi("C"), options(nostack))
            }
            Conduit::Hvc => {
                asm!("hvc #0", inout("x0") result, inout("x1") x1 => _,
                    inout("x2") x2 => _, inout("x3") x3 => _, clobber_abi("C"), options(nostack))
            }
        }
    }
    Ok(result as i64)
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

    #[test]
    fn only_success_starts_a_cpu() {
        assert_eq!(cpu_on_result(0), Ok(()));
        assert!((-10..0).chain([1]).all(|code| cpu_on_result(code).is_err()));
        assert_eq!(cpu_on_result(-4), Err("psci says it is on already"));
    }
}
