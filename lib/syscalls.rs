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

/// The `rfork` flag that makes a child process.  A call without it, or
/// with any flag that is not one of the two flags below, returns -1.
/// The number is Plan 9's.
pub const RFPROC: u64 = 1 << 4;

/// The `rfork` flag that makes the child parentless, so nobody collects
/// it.  The number is Plan 9's.
pub const RFNOWAIT: u64 = 1 << 6;