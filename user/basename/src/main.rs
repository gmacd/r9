//! Plan 9's `basename`: `basename [-d] string [suffix]` prints what follows the last slash
//! of `string`, without `suffix` when it ends with that.  With `-d` it prints what is before
//! that slash instead, or `.` when there is none, and has no use for `suffix`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::path;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut wants_directory = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'd' => wants_directory = true,
            _ => usage(),
        }
    }
    let mut operands = flags.operands();
    let (Some(string), suffix, None) = (operands.next(), operands.next(), operands.next()) else {
        usage()
    };
    let part = match suffix {
        _ if wants_directory => path::head(string),
        suffix => path::tail(string, suffix.unwrap_or("")),
    };
    libr9::println!("{part}");
}

fn usage() -> ! {
    libr9::usage("basename [-d] string [suffix]")
}
