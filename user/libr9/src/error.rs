//! How a program says what went wrong, and how it ends.

use core::fmt;

use crate::one_thread::OneThread;
use crate::{Error, args, eprintln, output, path, syscall};

/// The last error reported, which the program exits with.
static REPORTED: OneThread<Option<Error>> = OneThread::new(None);

/// Whether [`report`] prints nothing.
static QUIET: OneThread<bool> = OneThread::new(false);

/// Why the last system call that failed did so.
pub fn last_error() -> Error {
    Error::from(syscall::errstr(&mut [0; crate::ERRSTR_LEN]).unwrap_or(""))
}

/// The result of a system call that says only whether it was `done`.
pub(crate) fn check(done: bool) -> Result<(), Error> {
    if done { Ok(()) } else { Err(last_error()) }
}

/// Print `program: what: error` to descriptor 2, and have the program exit with
/// `err` when `main` returns, unless there is a later one.  `what` is the operand,
/// file or step at fault.
pub fn report(what: &str, err: Error) {
    if !QUIET.with(|quiet| *quiet) {
        eprintln!("{}", Line(what, err));
    }
    REPORTED.with(|reported| *reported = Some(err));
}

/// Have [`report`] and [`fail`] print nothing from now on, for a command that only
/// gives a status.  The program still exits with the error, and [`usage`] still
/// prints.
pub fn quiet() {
    QUIET.with(|quiet| *quiet = true);
}

/// The last error reported, for a command that has a status of its own to give
/// when there is none.
pub fn reported() -> Option<Error> {
    REPORTED.with(|reported| *reported)
}

/// Start again with no error reported, in a new process.
pub(crate) fn forget_reported() {
    REPORTED.with(|reported| *reported = None);
}

/// [`report`] the error and end the program with it.
pub fn fail(what: &str, err: Error) -> ! {
    report(what, err);
    exits(err.as_str())
}

/// Print `usage: ` and `synopsis`, such as `cat [file ...]`, to descriptor 2, and
/// end the program with `usage`.
pub fn usage(synopsis: &str) -> ! {
    eprintln!("usage: {synopsis}");
    exits("usage")
}

/// End the program with `msg` as its status, once buffered output is written.
/// When `msg` is empty that is the last error reported, or success when there is
/// none.  Only the first 64 bytes of `msg` count.  A note handler may call this.
pub fn exits(msg: &str) -> ! {
    output::flush();
    match REPORTED.try_with(|reported| *reported).flatten() {
        Some(err) if msg.is_empty() => syscall::exits(err.as_str()),
        _ => syscall::exits(msg),
    }
}

/// The line that says that `what` failed.
pub(crate) struct Line<'a>(pub &'a str, pub Error);

impl fmt::Display for Line<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let program = path::base_name(args().next().unwrap_or("?"));
        write!(f, "{program}: {}: {}", self.0, self.1)
    }
}
