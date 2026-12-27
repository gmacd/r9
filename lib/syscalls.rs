/// The number of the `exits` call, the first call: it ends the process
/// with the message its first two arguments name, a pointer and a byte
/// length, as the reason its parent collects.
pub const EXITS: u64 = 0;

/// The number of the `rfork` call: with [`RFPROC`], it makes a child
/// that is a copy of the caller, returning 0 in the child and the
/// child's pid in the parent.
pub const RFORK: u64 = 1;

/// The number of the `await` call: it waits for any child of the caller
/// to exit and writes the wait message `<pid> <message>` into the
/// caller's buffer, returning its length.
pub const AWAIT: u64 = 2;

/// The number of the `brk` call: it sets the end of the caller's data
/// segment to the address its first argument names, returning 0 or -1.
pub const BRK: u64 = 3;

/// The number of the `sleep` call: the caller sleeps for the number of
/// milliseconds its first argument names — 0 yields the processor — and
/// returns 0.
pub const SLEEP: u64 = 4;

/// The number of the `nsec` call: it returns the machine's monotonic
/// clock in nanoseconds.  There is no real time clock yet.
pub const NSEC: u64 = 5;

/// The `rfork` flag that makes a child process.  A call without it, or
/// with any flag that is not one of the two flags below, returns -1.
/// The number is Plan 9's.
pub const RFPROC: u64 = 1 << 4;

/// The `rfork` flag that makes the child parentless, so nobody collects
/// it.  The number is Plan 9's.
pub const RFNOWAIT: u64 = 1 << 6;