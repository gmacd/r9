//! The checks that a process blocked in a call ends when it is killed.  Nothing else
//! would ever wake these: each is awaited before what it waits for is let go.

use super::*;

/// How long the child of the check of `sleep` asks to sleep: an hour.
const LONG_MS: u64 = 60 * 60 * 1000;

/// The type of a 9P message that asks for a read.
const TREAD: u8 = 116;

/// The processes that read a file of the held server at once: more than 32, which was once the
/// most that a mount had unanswered, and few enough for the process table.
const READERS: usize = 34;

/// The bytes the files of the held server may take.
const BUDGET: usize = 1024 * 1024;

/// Run every check.
pub fn check() {
    check_pipe();
    check_queued_reader();
    check_sleep();
    check_held();
}

/// End the program, saying that `what` went wrong, unless `is_right`.
fn expect(is_right: bool, what: &str) {
    if !is_right {
        libr9::eprintln!("selftest: interrupt: {what}");
        libr9::exits("selftest: a check of interruption failed");
    }
}

/// A child, made with `flags`, that does `blocks`, which must not return.
pub(super) fn child(flags: u64, blocks: impl FnOnce()) -> u64 {
    match libr9::rfork(libr9::RFPROC | flags) {
        Some(libr9::Forked::Child) => {
            blocks();
            libr9::exits("not blocked")
        }
        Some(libr9::Forked::Parent(pid)) => pid,
        None => libr9::exits("selftest: the fork for a check of interruption failed"),
    }
}

/// Wait until the process `pid` is asleep.  One that has ended never will be, and that fails
/// here, because its end would otherwise look like a hang.
#[track_caller]
pub(super) fn wait_asleep(pid: u64) {
    if !falls_asleep(pid) {
        let at = core::panic::Location::caller();
        libr9::eprintln!("selftest: {at}: process {pid} has ended and won't sleep");
        libr9::exits("selftest: a process ended that had to sleep");
    }
}

/// Wait until the process `pid` is asleep or has ended, and return whether it is asleep.
/// `/proc` shows nothing of a process that has ended, whether its parent has waited for it or
/// not.
pub(super) fn falls_asleep(pid: u64) -> bool {
    loop {
        match process(pid, &mut [0; PROC_BUF_LEN]).map(|(_, state, _)| state == "Sleeping") {
            Some(true) => return true,
            Some(false) => libr9::sleep(1),
            None => return false,
        };
    }
}

/// Wait until the child `pid` is asleep, kill it, and collect it.
fn kill_asleep(pid: u64) {
    wait_asleep(pid);
    expect(write_ctl(pid, b"kill"), "a kill failed");
    let mut buf = [0; AWAIT_BUF_LEN];
    let msg = libr9::await_child(&mut buf);
    expect(msg.is_some_and(|msg| exited_with(msg, "killed")), "a child was not killed");
}

/// A child that reads an empty pipe, which stays open.
fn check_pipe() {
    let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
    kill_asleep(child(0, || {
        let _ = libr9::read(r, &mut [0; 8]);
    }));
    let mut byte = [0];
    let is_whole = libr9::write_all(w, b"x") && libr9::read(r, &mut byte) == Some(1);
    expect(is_whole && libr9::close(r) && libr9::close(w), "the pipe did not go on");
    libr9::println!("interrupt: pipe ok");
}

/// Two children that read one empty pipe, at the descriptor's own offset, where the
/// second waits for its turn on the descriptor, and at one they give, where it waits
/// for its turn on the pipe.  The second is killed, and the first still gets what
/// is written then.
fn check_queued_reader() {
    for offset in [-1, 0] {
        let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
        let [_, second] = [(); 2].map(|_| {
            let pid = child(0, || {
                let mut buf = [0; 8];
                if libr9::pread(r, &mut buf, offset) == Some(1) && buf[0] == b'x' {
                    libr9::exits("fed");
                }
            });
            wait_asleep(pid);
            pid
        });
        kill_asleep(second);
        expect(libr9::write_all(w, b"x"), "a pipe with a reader was not written");
        let mut buf = [0; AWAIT_BUF_LEN];
        let msg = libr9::await_child(&mut buf);
        expect(msg.is_some_and(|msg| exited_with(msg, "fed")), "the first reader got nothing");
        expect(libr9::close(r) && libr9::close(w), "a close failed");
    }
    libr9::println!("interrupt: queued reader ok");
}

/// A child in a long `sleep`.
fn check_sleep() {
    kill_asleep(child(0, || {
        libr9::sleep(LONG_MS);
    }));
    libr9::println!("interrupt: sleep ok");
}

/// Children that read and exec a file of a server that answers everything but reads.
/// The server says so when it has one.  Its connection goes on, and it ends when it
/// is unmounted, so nothing of the children is left there.  The connection may close
/// before its last reply is written, which is no failure.
fn check_held() {
    let (Some((ours, theirs)), Some((held, holds))) = (libr9::pipe(), libr9::pipe()) else {
        libr9::exits("selftest: the pipes of a held server were not made")
    };
    let flags = libr9::RFFDG | libr9::RFCNAMEG;
    child(flags, || {
        expect(libr9::close(ours) && libr9::close(held), "a server did not start");
        let is_held = |message: &[u8]| message[4] == TREAD && libr9::write_all(holds, b"h");
        let read = |buf: &mut [u8]| libr9::read(theirs, buf);
        let write = |buf: &[u8]| libr9::write_all(theirs, buf);
        if let Ok(tree) = memfs::Tree::new(BUDGET, "none") {
            let mut server = fileserver::Server::new(tree, || 0);
            server.set_checks(false);
            let _ = fileserver::serve_holding(&mut server, is_held, read, write);
        }
        libr9::exits("served")
    });
    expect(libr9::close(theirs) && libr9::close(holds), "the ends of a server did not close");
    let is_mounted = libr9::mount(ours, u64::MAX, "/mnt", libr9::MREPL | libr9::MCREATE, None);
    expect(is_mounted && libr9::close(ours), "a held server was not mounted");
    let file = libr9::create("/mnt/note", libr9::ORDWR, 0o755).unwrap_or(BAD_FD);
    expect(libr9::write_all(file, b"a note"), "a file of a held server was not written");

    for (name, does_exec) in [("read", false), ("exec", true)] {
        let pid = child(0, || {
            if does_exec {
                libr9::exec("/mnt/note", &[]);
            } else {
                let _ = libr9::pread(file, &mut [0; 8], 0);
            }
        });
        expect(libr9::read(held, &mut [0]) == Some(1), "a server held nothing");
        kill_asleep(pid);
        let mut buf = [0; STAT_BUF_LEN];
        expect(libr9::stat("/mnt/note", &mut buf).is_some(), "a held server did not go on");
        libr9::println!("interrupt: held {name} ok");
    }

    check_many_held(file, held);

    expect(libr9::close(file) && libr9::close(held), "a close failed");
    expect(libr9::unmount(None, "/mnt"), "a held server was not unmounted");
    let mut buf = [0; AWAIT_BUF_LEN];
    let msg = libr9::await_child(&mut buf);
    expect(msg.is_some_and(|msg| exited_with(msg, "served")), "a held server did not end");
}

/// Many children read `file` of the held server at once, which says so for each through
/// `held`.  The server still answers what else it is asked, and every child can be killed.
fn check_many_held(file: u64, held: u64) {
    let readers = [(); READERS].map(|_| {
        let pid = child(0, || {
            let _ = libr9::pread(file, &mut [0; 8], 0);
        });
        expect(libr9::read(held, &mut [0]) == Some(1), "a server did not hear of a read");
        pid
    });
    let goes_on = || {
        let other = libr9::open("/mnt/note", libr9::OWRITE).unwrap_or(BAD_FD);
        libr9::write_all(other, b"another") && libr9::close(other)
    };
    expect(goes_on(), "a server with many reads did not go on");
    readers.into_iter().for_each(kill_asleep);
    expect(goes_on(), "a server did not go on after many kills");
    libr9::println!("interrupt: many held ok");
}
