//! What calls take, in nanoseconds.  Under an emulator the numbers say little.

use libr9::{File, Forked};

/// The argument with which the program runs only [`print`].
pub const COST: &str = "cost";

/// How often each call is made.
const CALLS: i64 = 100_000;
const TRIPS: i64 = 10_000;

/// Print what a call that does nearly nothing takes, one that gives up the CPU, and a byte
/// through a pipe to another process and one back.
pub fn print() {
    let call = each(CALLS, || {
        core::hint::black_box(libr9::nsec());
    });
    let sleep = each(CALLS, || {
        libr9::sleep(0);
    });
    let trip = trip().unwrap_or_else(|err| libr9::fail("pipe", err));
    libr9::println!("cost: a call {call} ns, sleep(0) {sleep} ns, a byte there and back {trip} ns");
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
