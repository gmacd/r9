//! Plan 9's `date`: `date [-un] [seconds]` prints the date and time.  With an operand
//! it prints that many seconds since the epoch; with none it prints the time
//! `#c/time` gives, which is since boot on a machine whose clock nobody set.  `-n`
//! prints the seconds as a decimal number.  `-u` is accepted and does nothing, for the
//! date is always GMT.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::Date;

/// The file whose first number is the seconds since the epoch.
const TIME: &str = "#c/time";

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut numeric = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'n' => numeric = true,
            'u' => {}
            _ => usage(),
        }
    }
    let mut operands = flags.operands().peekable();
    let seconds = match operands.next() {
        None => match libr9::file_number(TIME) {
            Ok(seconds) => seconds.cast_signed(),
            Err(err) => libr9::fail(TIME, err),
        },
        Some(text) if operands.peek().is_none() => match decimal(text) {
            Some(seconds) => seconds,
            None => usage(),
        },
        Some(_) => usage(),
    };
    if numeric {
        libr9::println!("{seconds}");
    } else {
        libr9::println!("{}", Date::from_seconds(seconds));
    }
}

fn usage() -> ! {
    libr9::usage("date [-un] [seconds]")
}

/// `text` as a decimal number with no sign, or `None` when it is not one.
fn decimal(text: &str) -> Option<i64> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}
