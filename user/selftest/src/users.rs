//! The checks of whom a process belongs to: everybody may become `none`, and only the host's owner
//! anybody else.

use alloc::format;
use alloc::string::String;

use libr9::{Error, File, Forked, ORDWR, OREAD, OWRITE, RFENVG, RFFDG, RFNAMEG, RFPROC, Stat};

use super::harness::{capture, expect, write_file};
use super::windows::wait_quietly;

/// The error for a name that may not be taken.
const ERR_PERM: &str = "permission denied";

/// The error for a process that shares a group.
const ERR_SHARED: &str = "files, name space, environment or memory are shared";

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
    check_names(&user);
    check_processes(&user);
    in_child(OWN, check_none);
    in_child(OWN, check_groups);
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

/// What a user posts, and the segments they make, are theirs: another, or another process of `none`,
/// neither opens nor removes them, and trusts no server there.  A pipe is posted once.
fn check_names(user: &File) {
    let as_user = |name: &str, check: &dyn Fn()| {
        in_child(OWN, || {
            expect(user.write(name.as_bytes()).is_ok(), "the owner can't change");
            check()
        });
    };
    let is_refused = |result: Result<(), Error>| result.is_err_and(|err| err == ERR_PERM);
    let open = |path| File::open(path, ORDWR).map(drop);
    let posted = post("/srv/hosts", 0o666);
    posted.unwrap_or_else(|err| libr9::fail("/srv/hosts", err));
    as_user("ann", &|| expect(libr9::open_post("/srv/hosts").is_ok(), "ann trusts not the host"));
    expect(libr9::path_remove("/srv/hosts").is_ok(), "the host's name stays");
    for (maker, other) in [("ann", "bob"), ("ann", "none"), ("none", "none"), ("none", "ann")] {
        as_user(maker, &make_names);
        as_user(other, &|| {
            expect(is_refused(open("/srv/users")), "another opens a post");
            expect(is_refused(open("#g/users/ctl")), "another opens a segment");
            expect(is_refused(libr9::path_remove("/srv/users")), "another removes a post");
            expect(is_refused(libr9::path_remove("#g/users")), "another removes a segment");
            let server = libr9::open_post("/srv/shared");
            expect(server.is_err_and(|err| err == "posted by another user"), "it is trusted");
        });
        let make_segment = || File::create("#g/users", OREAD, libr9::DMDIR | 0o700).map(drop);
        let is_replaced = post("/srv/users", 0o600).is_ok() && make_segment().is_ok();
        expect(is_replaced, "a name is kept from the host's owner");
        as_user(maker, &|| {
            let names = [post("/srv/users", 0o600), make_segment(), open("/srv/users")];
            expect(names.into_iter().all(|made| made.is_err()), "a name is taken from the owner");
        });
        for path in ["/srv/users", "/srv/shared", "#g/users"] {
            expect(libr9::path_remove(path).is_ok(), "the host's owner can't remove a name");
        }
    }
}

/// A program that waits: only its user looks into it and ends it, for `none` in the same note group,
/// and the host's owner.
fn check_processes(user: &File) {
    let look = |pid: u64, may: bool| {
        for (name, mode) in [("ctl", ORDWR), ("mem", OREAD), ("fd", OREAD), ("note", OWRITE)] {
            let opened = File::open(&format!("/proc/{pid}/{name}"), mode);
            expect(opened.map_or_else(|err| !may && err == ERR_PERM, |_| may), name);
        }
        expect(!read(&format!("/proc/{pid}/status")).is_empty(), "no status");
    };
    let become_one = |name: &str| {
        expect(user.write(name.as_bytes()).is_ok(), "the owner can't change");
    };
    for name in ["ann", "none"] {
        let child = libr9::fork(RFPROC | OWN).unwrap_or_else(|err| libr9::fail("a child", err));
        let Forked::Parent(pid) = child else {
            become_one(name);
            let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("a pid", err));
            in_child(0, || look(own, false));
            libr9::exec("/boot/bin/sleep", &["100"]);
            libr9::exits("no sleep")
        };
        let runs = wait_quietly(|| read(&format!("/proc/{pid}/args")).ends_with("sleep 100"));
        expect(runs, "sleep doesn't run");
        look(pid, true);
        in_child(OWN, || {
            become_one("ann");
            look(pid, name == "ann");
        });
        in_child(OWN, || {
            become_one("none");
            look(pid, false);
        });
        let kill =
            File::open(&format!("/proc/{pid}/ctl"), OWRITE).and_then(|ctl| ctl.write(b"kill"));
        expect(kill.is_ok() && libr9::wait().is_ok(), "the host's owner can't end it");
    }
}

/// `none` runs a command as `none`, with its input and output and nothing else that its caller has: no
/// variable, open file or mount of those here.  It can write its `/tmp`, which isn't the caller's.
fn check_none() {
    const KEPT: u64 = 40;
    let own = File::open("/boot/lib/motd", OREAD).and_then(|file| file.dup_to(KEPT));
    let bound = libr9::path_bind("/boot/lib", "/mnt", libr9::MREPL);
    let is_ready = own.is_ok() && bound.is_ok() && libr9::putenv("secret", b"x").is_ok();
    expect(is_ready, "nothing to hide");
    write_file("/tmp/owners", b"");
    expect(libr9::path_chdir("/boot/rc").is_ok(), "no /boot/rc");
    // The check runs in a fresh boot name space, whose /bin is empty until init or none binds the
    // boot programs there; the rc below looks for cat, echo, test and pwd on its path, . and /bin.
    expect(libr9::path_bind("/boot/bin", "/bin", libr9::MREPL).is_ok(), "no /bin for rc");
    let script = "echo `{cat /dev/user} $user $home $path $service; cat
        for(i in /env/secret /fd/40 /mnt/motd /tmp/owners) if(test -e $i) echo $i
        echo made >/tmp/f; cat /tmp/f; test -w /dev/time || echo no; pwd";
    let seen = "none none /tmp /bin . terminal\nin\nmade\nno\n/boot/rc\n";
    let sees = capture("/boot/bin/rc", &["-c", script], b"in\n");
    let is_seen = |name: &str| sees.output.contains(name);
    expect(
        ["/env/secret", "/fd/40", "/mnt/motd", "/tmp/owners"].map(is_seen) == [true; 4],
        "hidden",
    );
    capture("/boot/bin/none", &["rc", "-c", script], b"in\n").expect_ok(seen);

    let file = "/tmp/lines";
    write_file(file, b"# nothing\nbind /no /mnt\nbindd /boot /mnt\ncd /boot/lib\n");
    let unknown = "/tmp/lines:3: unknown command\n";
    let args = ["-n", file, "/boot/bin/pwd"];
    capture("/boot/bin/none", &args, b"").expect_error("/boot/lib\n", unknown, "");
    let args = [&["-d"], &args[..]].concat();
    let both = format!("/tmp/lines:2: file does not exist\n{unknown}");
    capture("/boot/bin/none", &args, b"").expect_error("/boot/lib\n", &both, "");
    let ran = capture("/boot/bin/none", &["-n", "/tmp/no", "/boot/bin/echo", "a"], b"");
    ran.expect_error("", "none: /tmp/no: file does not exist\n", "none: file does not exist");

    in_child(OWN, || {
        let given =
            File::open("/tmp/owners", OREAD).unwrap_or_else(|err| libr9::fail("given", err));
        write_file("/dev/user", b"none");
        let change = Stat { mode: 0o666, ..Stat::unchanged() };
        let is_refused = !libr9::fwstat(given.fd(), &change);
        expect(is_refused && libr9::last_error() == ERR_PERM, "none changed a file it was given");
    });
    in_child(OWN, || {
        write_file("/dev/user", b"ann");
        capture("/boot/bin/ramfs", &["/tmp"], b"").expect_ok("");
        check_own_change();
    });
    check_own_change();
    let halts = capture("/boot/bin/none", &["rc", "-c", "exit halt"], b"");
    halts.expect_error("", "", "none: halt");
    let ended = interrupt(&["sleep", "4321"], "/bin/sleep 4321", None);
    expect(ended == "none: interrupted", "an interrupt doesn't end what none runs");
    for ms in 0..40 {
        interrupt(&["sleep", "4321"], "/bin/sleep 4321", Some(ms));
    }
}

/// Whoever opened a file on a mount of their own changes its mode and its length by the descriptor, and
/// so does a child that got it.
fn check_own_change() {
    let path = "/tmp/changed";
    write_file(path, b"longer");
    let file = File::open(path, OREAD).unwrap_or_else(|err| libr9::fail(path, err));
    let change = |mode, length| {
        let change = Stat { mode, length, ..Stat::unchanged() };
        file.wstat(&change).unwrap_or_else(|err| libr9::fail("a change by a descriptor", err));
        let stat = libr9::path_stat(path).unwrap_or_else(|err| libr9::fail(path, err));
        let is_so = (stat.mode & 0o777, stat.length) == (mode, length);
        expect(is_so, "a change by a descriptor isn't there");
    };
    change(0o600, 4);
    in_child(0, || change(0o640, 2));
}

/// Have `none` run `args`, send an interrupt to its own note group, and return the status that it ends
/// with when no process has the arguments `command`.  The interrupt comes once one has them, or `after`
/// so many milliseconds, whatever has been done by then.
fn interrupt(args: &[&str], command: &str, after: Option<u64>) -> String {
    let child = libr9::fork(RFPROC | RFFDG | libr9::RFNOTEG);
    let Forked::Parent(pid) = child.unwrap_or_else(|err| libr9::fail("none", err)) else {
        libr9::exec("/boot/bin/none", args);
        libr9::exits("not run")
    };
    let runs = || {
        let all = libr9::processes().unwrap_or_default();
        let args = |pid| crate::harness::try_read_file(&format!("/proc/{pid}/args"));
        all.iter()
            .any(|one| args(one.pid).is_ok_and(|args| args.trim_ascii_end() == command.as_bytes()))
    };
    match after {
        Some(ms) => _ = libr9::sleep(ms),
        None => expect(wait_quietly(runs), "none doesn't run its command"),
    }
    write_file(&format!("/proc/{pid}/notepg"), b"interrupt");
    let ended = libr9::wait().unwrap_or_else(|err| libr9::fail("none", err));
    expect(ended.pid == pid && !runs(), "none ended before its command");
    ended.status.as_str().into()
}

/// A file that is saved again keeps its group, though its directory has another.  Who can't give it that
/// writes to the old file.
fn check_groups() {
    const FILE: &str = "/mnt/file";
    let host = read("/dev/hostowner");
    let started = libr9::start_server(&[], |connection| {
        let read = |buf: &mut [u8]| connection.read(buf).ok();
        memfs::serve(16 << 20, "ann", || 0, read, |buf| connection.write(buf).is_ok())
    });
    let server = started.unwrap_or_else(|err| libr9::fail("a server of ann's", err));
    let mount = || {
        let mounted = libr9::path_mount(&server, "/mnt", libr9::MCREATE, None);
        mounted.unwrap_or_else(|err| libr9::fail("/mnt", err));
    };
    let works = |command: &str, args: &[&str]| capture(command, args, b"").expect_ok("");
    let state = || {
        let stat = libr9::path_stat(FILE).unwrap_or_else(|err| libr9::fail(FILE, err));
        (stat.uid, stat.gid, stat.mode & 0o777, stat.qid.path)
    };
    in_child(OWN, || {
        write_file("/dev/user", b"ann");
        mount();
        works("/boot/bin/chmod", &["777", "/mnt"]);
    });
    mount();
    write_file(FILE, b"old");
    expect(state().1 == "ann", "a new file hasn't the group of its directory");
    works("/boot/bin/chgrp", &[&host, FILE]);
    works("/boot/bin/chmod", &["666", FILE]);
    let refused = format!("chgrp: {FILE}: permission denied\n");
    let ran = capture("/boot/bin/chgrp", &["ann", FILE], b"");
    ran.expect_error("", &refused, "permission denied");
    let old = state();
    works("/boot/bin/cp", &["/boot/lib/motd", FILE]);
    let new = state();
    expect(new.3 != old.3, "a file wasn't replaced");
    expect((&new.0, &new.1, new.2) == (&host, &host, 0o666), "a saved file has another group");
    in_child(OWN, || {
        write_file("/dev/user", b"ann");
        mount();
        works("/boot/bin/cp", &["/boot/lib/namespace", FILE]);
        expect(state() == new, "a file is replaced that can't keep its group");
        expect(read(FILE) == read("/boot/lib/namespace"), "a file wasn't written in place");
    });
}

/// Post a pipe for this user and one for everybody, and make a segment.
fn make_names() {
    for (path, perm) in [("/srv/users", 0o600), ("/srv/shared", 0o666)] {
        let made = post(path, perm).and_then(|_| File::open(path, ORDWR));
        let _ = made.unwrap_or_else(|err| libr9::fail(path, err));
    }
    let is_trusted = libr9::open_post("/srv/users").is_ok();
    expect(is_trusted == (read("/dev/user") != "none"), "the wrong posts are trusted");
    let segment = File::create("#g/users", OREAD, libr9::DMDIR | 0o700);
    let ctl = segment.and_then(|_| File::open("#g/users/ctl", OWRITE));
    expect(ctl.and_then(|ctl| ctl.write(b"size 4096")).is_ok(), "a segment is not one's own");
}

/// Have another user post a pipe at `path`, open to all, that nobody answers for as long as what this
/// gives is kept.
pub fn squat(path: &str) -> File {
    let (end, other_end) = File::pipe().unwrap_or_else(|err| libr9::fail("a pipe", err));
    in_child(OWN, || {
        let user = File::open("/dev/user", ORDWR).and_then(|user| user.write(b"ann"));
        let perm = libr9::DMMOUNT | 0o666;
        expect(user.is_ok() && post_end(&end, path, perm).is_ok(), "nobody squats");
    });
    other_end
}

/// Post an end of a new pipe at `path`.
fn post(path: &str, perm: u32) -> Result<(), Error> {
    post_end(&File::pipe()?.0, path, perm)
}

/// Post `end`, of a pipe, at `path`, which then can't be posted at another name.
fn post_end(end: &File, path: &str, perm: u32) -> Result<(), Error> {
    let number = format!("{}", end.fd());
    File::create(path, OWRITE, perm)?.write(number.as_bytes())?;
    let again = File::create("/srv/again", OWRITE, 0o600)?.write(number.as_bytes());
    expect(again.is_err_and(|err| err == "posted under another name"), "a pipe has two names");
    libr9::path_remove("/srv/again")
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
