//! The user programs embedded in the kernel image: `xtask` builds the user
//! workspace and puts the `init` ELF at `target/user/init.elf`, and this
//! module includes its bytes so the kernel image carries the program.  The
//! kernel does not run it yet; the loader comes later.  Under `cfg(test)`
//! there is no built ELF to include, so the program is empty.

#[cfg(not(test))]
pub static INIT: &[u8] = include_bytes!("../../target/user/init.elf");

#[cfg(test)]
pub static INIT: &[u8] = b"";
