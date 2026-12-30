//! Plan 9's `cal`: `cal [-s 1..7] [month] [year]` prints the calendar of a month, which is the current one when none is given, or
//! of a year when one above 12 is all that is given.  A month may have its name or the first three letters.
//! `-s` is the first day of the week, from 1 for Monday to 7 for Sunday, which it else is.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Date, Output, TIME};
use tools::cal::Calendar;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let calendar = Calendar::parse(libr9::args().skip(1), this_month)
        .unwrap_or_else(|| libr9::usage("cal [-s 1..7] [month] [year]"));
    write!(Output::stdout(), "{calendar}");
}

/// The current month and year.
fn this_month() -> (u32, u32) {
    let seconds = libr9::file_number(TIME).unwrap_or_else(|err| libr9::fail(TIME, err));
    let date = Date::from_seconds(seconds.cast_signed());
    (date.month.into(), u32::try_from(date.year).unwrap_or(1))
}
