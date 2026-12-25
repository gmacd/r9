// This needs to match KZERO in l.S
pub const KZERO: usize = 0xffff_8000_0000_0000;

/// The kernel virtual address at which `init_vm` maps the early console's
/// register page as device memory, so the early console keeps working once
/// the MMU is on.  It sits below the device VA range that
/// `vm::reserve_device_va` hands out, and above the kernel image and DTB
/// mappings, so nothing else claims it.
pub const EARLY_CONSOLE_VA: usize = KZERO + 0x1000_0000;
