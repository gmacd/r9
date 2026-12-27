//! Plan 9's `unmount`: `unmount [new] old` removes `new` from what is mounted
//! on `old`, or everything mounted there when `new` is not given, in the name
//! space the command shares with the process that ran it.  One run removes one
//! member: a union that was bound to `old` takes a run for each.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        usage()
    }
    let mut names = flags.operands();
    let (new, old) = match (names.next(), names.next(), names.next()) {
        (Some(old), None, None) => (None, old),
        (Some(new), Some(old), None) => (Some(new), old),
        _ => usage(),
    };
    if !libr9::unmount(new, old) {
        libr9::fail("unmount")
    }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::eprintln!("usage: unmount [new] old");
    libr9::exits("usage")
}
