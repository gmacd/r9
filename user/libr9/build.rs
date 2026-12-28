//! Links every program again when the linker script changes.  xtask passes the
//! script as a linker argument, which cargo does not look into, and every program
//! depends on this crate.

fn main() {
    println!("cargo::rerun-if-changed=../lib/user.ld");
}
