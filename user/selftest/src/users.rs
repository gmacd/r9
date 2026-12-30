//! The checks of whom a process belongs to: everybody may become `none`, and only the host's owner
//! anybody else.

use alloc::string::String;

use libr9::{File, Forked, ORDWR, OREAD, OWRITE, RFENVG, RFFDG, RFNAMEG, RFPROC};

use super::harness::expect;

/// The error for a name that may not be taken.
const ERR_PERM: &str = "permission denied";

/// The error for a process that shares a group.
const ERR_SHARED: &str = "files, name space or environment are shared";

/// What a process has for itself that changes its user.
const OWN: u64 = RFFDG | RFNAMEG | RFENVG;

/// Files that only the host's owner opens, and how.  One that this machine has not is passed over.
const HOSTS: [(&str, u64); 12] = [
    ("/dev/time", OWRITE),
    ("/dev/hostowner", ORDWR),
    ("/dev/wdctl", OWRITE),
    ("#f/fb", OREAD),
    ("#f/fbctl", OREAD),
    ("#i/mouse", OREAD),
    ("#i/kbd", OREAD),
    ("#i/mousein", OWRITE),
    ("#i/kbdin", OWRITE),
    ("#A/audio", OWRITE),
    ("#A/volume", OREAD),
    ("#S/sd0/data", OREAD),
];

/// Files that everybody opens, and how.
const EVERYBODYS: [(&str, u64); 8] = [
    ("/dev/cons", ORDWR),
    ("/dev/null", ORDWR),
    ("/dev/time", OREAD),
    ("/dev/hostowner", OREAD),
    ("/dev/wdctl", OREAD),
    ("/dev/consctl", OWRITE),
    ("/boot/bin/ls", OREAD),
    ("/env", OREAD),
];

/// Run every check.
pub fn check() {
    let owner = read("/dev/hostowner");
    expect(!owner.is_empty() && read("/dev/user") == owner, "selftest is not the host's owner's");
    let user = File::open("/dev/user", ORDWR).unwrap_or_else(|err| libr9::fail("/dev/user", err));
    for flags in [0, RFNAMEG | RFENVG, RFFDG | RFENVG, RFFDG | RFNAMEG] {
        in_child(flags, || {
            let refused = user.write(b"none").is_err_and(|err| err == ERR_SHARED);
            expect(refused && read("/dev/user") == owner, "a process that shares became none");
        });
    }
    in_child(OWN, || {
        expect(user.write(b"ann\n").is_ok() && read("/dev/user") == "ann", "the owner is not ann");
        let is_refused = |name: &str| user.write(name.as_bytes()).is_err_and(|err| err == ERR_PERM);
        expect(is_refused(&owner) && is_refused("ann") && is_refused("bob"), "ann took a name");
        in_child(OWN, || expect(read("/dev/user") == "ann", "a child has another user"));
        check_files();
        expect(user.write(b"none").is_ok() && read("/dev/user") == "none", "ann is not none");
        check_files();
        expect(is_refused(&owner) && is_refused("ann"), "none took a name");
        let own = libr9::own_pid().ok().and_then(|pid| libr9::process(pid).ok().flatten());
        expect(own.is_some_and(|own| own.owner == "none"), "the status has another user");
    });
    expect(read("/dev/user") == owner, "a child changed its parent's user");
    libr9::println!("users: ok");
}

/// This process, which is not the host's owner's, opens the files that it may and no others.
fn check_files() {
    for (path, mode) in HOSTS {
        let is_refused = File::open(path, mode).is_err_and(|err| err == ERR_PERM);
        expect(is_refused || libr9::path_stat(path).is_err(), path);
    }
    for (path, mode) in EVERYBODYS {
        expect(File::open(path, mode).is_ok(), path);
    }
    expect(File::create("/env/users", OWRITE, 0o666).is_ok(), "a variable is not made");
    expect(libr9::path_remove("/env/users").is_ok(), "a variable stays");
    let made = File::create("#c/new", OWRITE, 0o666);
    expect(made.is_err_and(|err| err == ERR_PERM), "a file is made among the console's");
}

/// Run `check` in a child made with `flags`, and wait for its end.
fn in_child(flags: u64, check: impl FnOnce()) {
    match libr9::fork(RFPROC | flags) {
        Ok(Forked::Child) => {
            check();
            libr9::exits("")
        }
        Ok(Forked::Parent(_)) => {
            expect(libr9::wait().is_ok_and(|ended| ended.status.is_empty()), "a child failed")
        }
        Err(err) => libr9::fail("a child", err),
    }
}

/// All that a read of the file at `path` gives.
fn read(path: &str) -> String {
    let mut text = [0; 64];
    let len = File::open(path, OREAD).and_then(|file| file.read(&mut text));
    let len = len.unwrap_or_else(|err| libr9::fail(path, err));
    String::from_utf8_lossy(&text[..len]).into()
}
