//! The boot archive embedded in the kernel image: `xtask` builds the user
//! workspace, packs every program as `bin/<name>` and the files of `user/archive` into
//! `target/user/boot.img`, and this module includes its bytes so the kernel
//! image carries the archive.  The root device serves it under `/boot` and
//! the kernel loads `init` from it when it boots.  Under `cfg(test)` there
//! is no built archive to include, so it is empty.

#[cfg(not(test))]
pub static BOOT: &[u8] = include_bytes!("../../target/user/boot.img");

#[cfg(test)]
pub static BOOT: &[u8] = b"";
