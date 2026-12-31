//! What calls take, in nanoseconds.  Under an emulator the numbers say little.

use libr9::{File, Forked, OREAD, OWRITE};

/// The argument with which the program runs only [`print`].
pub const COST: &str = "cost";

/// How often each call is made.
const CALLS: i64 = 100_000;
const TRIPS: i64 = 10_000;

/// The bytes of a large read or write, the most that one call moves.
const LARGE: usize = 8192;

/// Print what a call that does nearly nothing takes, one that gives up the CPU, a byte
/// through a pipe to another process and one back, and reads and writes of the kernel's own files.
pub fn print() {
    let call = each(CALLS, || {
        core::hint::black_box(libr9::nsec());
    });
    let sleep = each(CALLS, || {
        libr9::sleep(0);
    });
    let trip = trip().unwrap_or_else(|err| libr9::fail("pipe", err));
    libr9::println!("cost: a call {call} ns, sleep(0) {sleep} ns, a byte there and back {trip} ns");
    let [read, read_byte, write, write_byte] =
        copies().unwrap_or_else(|err| libr9::fail("/dev/zero", err));
    libr9::println!(
        "cost: a read of {LARGE} bytes {read} ns, of one {read_byte} ns, a write {write} ns, of one {write_byte} ns"
    );
    super::threads::print_waits();
}

/// What a read of [`LARGE`] bytes and of one takes, and a write of each, where the kernel does little
/// but copy them.
fn copies() -> Result<[i64; 4], libr9::Error> {
    let (zero, null) = (File::open("/dev/zero", OREAD)?, File::open("/dev/null", OWRITE)?);
    let mut buf = [1; LARGE];
    let mut failed = Ok(());
    let mut check = |moved: Result<usize, libr9::Error>| failed = failed.and(moved.map(|_| ()));
    let times = [
        each(CALLS, || check(zero.read(&mut buf))),
        each(CALLS, || check(zero.read(&mut buf[..1]))),
        each(CALLS, || check(null.write(&buf).map(|_| 0))),
        each(CALLS, || check(null.write(&buf[..1]).map(|_| 0))),
    ];
    failed.map(|()| times)
}

/// How long `act` takes on average, of `times`.
fn each(times: i64, mut act: impl FnMut()) -> i64 {
    let start = libr9::nsec();
    (0..times).for_each(|_| act());
    (libr9::nsec() - start) / times
}

fn trip() -> Result<i64, libr9::Error> {
    let (ours, theirs) = File::pipe()?;
    if let Forked::Child = libr9::fork(libr9::RFPROC | libr9::RFFDG)? {
        drop(ours);
        let mut byte = [0];
        while theirs.read(&mut byte) == Ok(1) && theirs.write(&byte).is_ok() {}
        libr9::exits("")
    }
    drop(theirs);
    let mut failed = Ok(());
    let took = each(TRIPS, || {
        let sent = ours.write(b"x").and_then(|()| ours.read(&mut [0]));
        if let Err(err) = sent {
            failed = Err(err);
        }
    });
    drop(ours);
    libr9::wait()?;
    failed.map(|()| took)
}
