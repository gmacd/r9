//! Plan 9's `comm`: `comm [-123] file1 file2` prints, of two files whose lines are in order, the lines only in
//! the first, those only in the second and those in both, in three columns.  A flag leaves its
//! column out, and `-` is standard input.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Input, Output};
use tools::comm;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut columns = [true; 3];
    while let Some(flag) = flags.next_flag() {
        let column = flag.to_digit(10).and_then(|digit| (digit as usize).checked_sub(1));
        *column.and_then(|column| columns.get_mut(column)).unwrap_or_else(|| usage()) = false;
    }
    let mut operands = flags.operands();
    let (Some(first), Some(second), None) = (operands.next(), operands.next(), operands.next())
    else {
        usage()
    };
    let mut out = Output::stdout();
    let mut inputs = [first, second].map(|name| {
        let input = Input::open_or_stdin(name).unwrap_or_else(|err| libr9::fail(name, err));
        (name, input)
    });
    let [mut first, mut second] = inputs.each_mut().map(|(name, input)| {
        |line: &mut _| input.line_into(line).unwrap_or_else(|err| libr9::fail(name, err))
    });
    comm::compare([&mut first, &mut second], columns, |tabs, line| {
        out.write(&b"\t\t"[..tabs]);
        out.write(line);
        out.write(b"\n");
    });
}

fn usage() -> ! {
    libr9::usage("comm [-123] file1 file2")
}
