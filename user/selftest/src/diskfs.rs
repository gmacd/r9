//! The checks of `diskfs`, the file server of a disk, on a file in `/tmp` that stands for
//! one.  Each prints a line, and nothing is left.

use alloc::{format, vec};

use libr9::{File, Stat, path_stat};

use crate::commands;
use crate::harness::{capture, expect, read_file, remove_all, write_file};
use crate::scripts::in_child;

const DISKFS: &str = "/boot/bin/diskfs";

/// The file that is the disk.
const IMAGE: &str = "/tmp/image";

/// The bytes of a block.
const BLOCK: usize = 4096;

/// The bytes of the disk.
const SIZE: u64 = 1024 * 1024;

/// Run every check.
pub fn check() {
    check_format();
    check_serve();
    check_commands();
    check_users();
    check_repair();
    remove_all(&[IMAGE]);
}

/// Expect `diskfs` with `args` to fail with `error` and print `errors` before that.
#[track_caller]
fn fails(args: &[&str], errors: &str, error: &str) {
    let errors = format!("{errors}diskfs: {IMAGE}: {error}\n");
    capture(DISKFS, args, b"").expect_error("", &errors, error);
}

/// A disk is formatted when it has no file system, or when that is forced.
fn check_format() {
    write_file(IMAGE, b"");
    fails(&["-f", IMAGE], "", "disk too small");
    let size = Stat { length: SIZE, ..Stat::unchanged() };
    libr9::path_wstat(IMAGE, &size).unwrap_or_else(|err| libr9::fail(IMAGE, err));
    fails(&[IMAGE], "", "not a file system");
    capture(DISKFS, &["-f", IMAGE], b"").expect_ok("");
    fails(&["-f", IMAGE], "", "has a file system already: -F replaces it");
    let refused = "is all one file system: -W writes the table all the same";
    let error = format!("prep: {IMAGE}: {refused}\n");
    capture("/boot/bin/prep", &["-w", IMAGE, "fs", "-"], b"").expect_error("", &error, refused);
    let cut = Stat { length: SIZE - 1, ..Stat::unchanged() };
    libr9::path_wstat(IMAGE, &cut).unwrap_or_else(|err| libr9::fail(IMAGE, err));
    fails(&[IMAGE], "", "disk smaller than its file system");
    fails(&["-f", IMAGE], "", "has a file system already: -F replaces it");
    libr9::path_wstat(IMAGE, &size).unwrap_or_else(|err| libr9::fail(IMAGE, err));
    capture(DISKFS, &["-F", IMAGE], b"").expect_ok("");
    for args in
        [&[][..], &["-f"], &["-r", "-f", IMAGE], &["-s"], &[IMAGE, IMAGE], &["-g", "ann", IMAGE]]
    {
        let errors = "usage: diskfs [-ar] [-s name] file | diskfs -f|-F file | \
                      diskfs -g user,... new file | diskfs -o|-O user file\n";
        capture(DISKFS, args, b"").expect_error("", errors, "usage");
    }
    libr9::println!("diskfs: format ok");
}

/// Start a server with `args` and mount what it posts as `name` on `/mnt`, with the post
/// removed, so that it ends when it is unmounted.
#[track_caller]
fn mount(args: &[&str], name: &str) {
    capture(DISKFS, args, b"").expect_ok("");
    let post = format!("/srv/{name}");
    capture("/boot/bin/mount", &["-c", &post, "/mnt"], b"").expect_ok("");
    remove_all(&[&post]);
}

/// Unmount the disk and wait until its server has ended.  An older one is the machine's own.
#[track_caller]
fn unmount() {
    capture("/boot/bin/unmount", &["/mnt"], b"").expect_ok("");
    wait_for_end();
}

/// Wait until the server that this process has started has ended.
#[track_caller]
fn wait_for_end() {
    let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    let is_served = || {
        let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        processes.iter().any(|process| process.name == "diskfs" && process.pid > own)
    };
    while is_served() {
        libr9::sleep(1);
    }
}

/// What is written is there after the server has ended and another has checked the disk,
/// with its time, also if somebody else had taken the name of that one.
fn check_serve() {
    let data = vec![7; 60_000];
    let old = Stat { mtime: 240_598_232, ..Stat::unchanged() };
    mount(&[IMAGE], "tmpimage");
    write_file("/mnt/large", &data);
    write_file("/mnt/old", b"old");
    write_file("/mnt/gone", b"gone");
    libr9::path_wstat("/mnt/old", &old).unwrap_or_else(|err| libr9::fail("/mnt/old", err));
    remove_all(&["/mnt/gone"]);
    unmount();
    let squatter = crate::users::squat("/srv/disk");
    mount(&["-s", "disk", IMAGE], "disk");
    drop(squatter);
    expect(read_file("/mnt/large") == data, "a file on a disk read back wrong");
    let is_right =
        path_stat("/mnt/old").is_ok_and(|stat| (stat.mtime, stat.length) == (old.mtime, 3));
    expect(is_right, "a file on a disk lost its time or length");
    expect(path_stat("/mnt/gone").is_err(), "a removed file was on the disk");
    remove_all(&["/mnt/large", "/mnt/old"]);
    unmount();
    check_interrupted();
    libr9::println!("diskfs: serve ok");
}

/// A server goes on when those that were with the process that started it get a note, such as
/// that of a ^C.
fn check_interrupted() {
    in_child(libr9::RFNOTEG, || {
        capture(DISKFS, &[IMAGE], b"").expect_ok("");
        let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("#c/pid", err));
        write_file(&format!("/proc/{own}/notepg"), b"interrupt");
    });
    capture("/boot/bin/mount", &["-c", "/srv/tmpimage", "/mnt"], b"").expect_ok("");
    remove_all(&["/srv/tmpimage"]);
    write_file("/mnt/after", b"after");
    expect(read_file("/mnt/after") == b"after", "a server did not go on after a note");
    remove_all(&["/mnt/after"]);
    unmount();
}

/// Another user, by a mount of their own, is held by the modes of files and by the groups of
/// `/adm/users`, and by nothing with `-a`.  All files of a user can be given to another,
/// and a whole disk to one, after which nobody else changes anything there.
fn check_users() {
    let write = |path: &str, text: &[u8]| {
        File::open(path, libr9::OWRITE | libr9::OTRUNC).and_then(|file| file.write(text))
    };
    let set = |path: &str, mode: u32, gid: &str| {
        let stat = Stat { mode, gid, ..Stat::unchanged() };
        libr9::path_wstat(path, &stat).unwrap_or_else(|err| libr9::fail(path, err));
    };
    let owner = libr9::own_user().unwrap_or_else(|err| libr9::fail("/dev/user", err));
    mount(&["-a", IMAGE], "tmpimage");
    capture("/boot/bin/mkdir", &["/mnt/adm"], b"").expect_ok("");
    write_file("/mnt/adm/users", b"1:dev::ann\n");
    for name in ["own", "shared", "open"] {
        write_file(&format!("/mnt/{name}"), b"text");
    }
    set("/mnt/own", 0o600, &owner);
    set("/mnt/shared", 0o660, "dev");
    set("/mnt/open", 0o666, &owner);
    unmount();

    for flags in ["-s", "-as"] {
        let has_checks = flags == "-s";
        as_ann(flags, || {
            expect(write("/mnt/own", b"ann").is_err() == has_checks, "a file of another");
            expect(write("/mnt/shared", b"ann").is_ok(), "a file of one's group");
            expect(write("/mnt/open", b"ann").is_ok(), "a file for everybody");
            let made = File::create("/mnt/new", libr9::OWRITE, 0o644);
            expect(made.is_err() == has_checks, "a file in another's directory");
            let muid = path_stat("/mnt/shared").map(|stat| stat.muid);
            expect(muid.is_ok_and(|muid| muid == "ann"), "ann wrote it");
        });
    }

    let said = format!("diskfs: {IMAGE}: files given to bob: 1\n");
    capture(DISKFS, &["-g", "ann", "bob", IMAGE], b"").expect_ok(&said);
    mount(&["-a", IMAGE], "tmpimage");
    let uid = path_stat("/mnt/new").map(|stat| stat.uid);
    expect(uid.is_ok_and(|uid| uid == "bob"), "it isn't bob's");
    unmount();

    let say = |gave: &str, closed: &str, dirs: &str, made: &str, end: &str| {
        let start = format!("diskfs: {IMAGE}:");
        format!(
            "{start} {gave} 5 of 7 files and directories to r9\n\
             {start} {closed} 2 of them that others could write\n{dirs}\
             {start} {made} /adm new, with r9 as the owner of the machine, \
             and the old one is called /adm.old\n{end}"
        )
    };
    let end = format!("diskfs: {IMAGE}: nothing is changed: copy the disk, then -O does it\n");
    let dirs = format!("diskfs: {IMAGE}:   2 in /\n");
    let would = say("would give", "would close", &dirs, "would make", &end);
    for _ in 0..2 {
        capture(DISKFS, &["-o", "r9", IMAGE], b"").expect_ok(&would);
    }
    capture(DISKFS, &["-O", "r9", IMAGE], b"").expect_ok(&say("gave", "closed", "", "made", ""));
    capture(DISKFS, &["-o", "r9", IMAGE], b"").expect_ok(&format!(
        "diskfs: {IMAGE}: all is done: 7 files and directories are r9's, and /adm is right\n"
    ));
    as_ann("-s", || {
        for name in ["own", "shared", "open", "new", "adm/users", "adm/owner", "adm/keys"] {
            expect(write(&format!("/mnt/{name}"), b"ann").is_err(), "a file that was given");
        }
        for dir in ["", "adm/", "adm.old/"] {
            let made = File::create(&format!("/mnt/{dir}ann"), libr9::OWRITE, 0o644);
            expect(made.is_err(), "a directory that was given");
        }
        for name in ["adm/keys", "adm.old/users"] {
            let read = File::open(&format!("/mnt/{name}"), libr9::OREAD);
            expect(read.is_err(), "what only the owner may read");
        }
        expect(read_file("/mnt/adm/owner") == b"r9 nologin\n", "the owner of the machine");
    });
    check_passwords();
    check_new_user(&owner);
    check_login();
    mount(&["-a", IMAGE], "tmpimage");
    remove_all(&["/mnt/own", "/mnt/shared", "/mnt/open", "/mnt/new"]);
    remove_all(&["/mnt/adm/owner", "/mnt/adm/users", "/mnt/adm/keys", "/mnt/adm"]);
    remove_all(&["/mnt/adm.old/users", "/mnt/adm.old"]);
    remove_all(&["/mnt/usr/ann/made", "/mnt/usr/ann/lib/profile", "/mnt/usr/ann/lib"]);
    remove_all(&["/mnt/usr/ann/tmp", "/mnt/usr/ann", "/mnt/usr"]);
    let own = Stat { uid: &owner, gid: &owner, ..Stat::unchanged() };
    libr9::path_wstat("/mnt", &own).unwrap_or_else(|err| libr9::fail("/mnt", err));
    unmount();
    libr9::println!("diskfs: users ok");
}

/// Do `f` with the disk posted as `/srv/disk` and mounted on `/n/disk`, with its checks.
fn with_disk(f: impl FnOnce()) {
    capture(DISKFS, &["-s", "disk", IMAGE], b"").expect_ok("");
    in_child(libr9::RFNAMEG, || {
        capture("/boot/bin/mount", &["-c", "/srv/disk", "/n/disk"], b"").expect_ok("");
        f();
    });
    remove_all(&["/srv/disk"]);
    wait_for_end();
}

/// The files that stand for the console, and where.
const CONSOLE: [(&str, &str); 2] = [("/tmp/keys", "/dev/cons"), ("/tmp/ctl", "/dev/consctl")];

fn bind_console() {
    for (new, old) in CONSOLE {
        libr9::path_bind(new, old, libr9::MREPL).unwrap_or_else(|err| libr9::fail(old, err));
    }
}

/// `login` runs a shell for who has the right password, with their own rights and nothing else, and says the
/// same of a wrong name as of a wrong password.  A home that another has taken is refused, the owner's too.
/// Only the host's owner can let somebody in, make a user or set a password.
fn check_login() {
    const LOGIN: &str = "/boot/bin/login";
    mount(&["-a", IMAGE], "tmpimage");
    capture("/boot/bin/mkdir", &["/mnt/usr/ann/lib"], b"").expect_ok("");
    write_file("/mnt/usr/ann/lib/profile", b"echo profile\n");
    unmount();
    let asked = "password: \n";
    write_file(CONSOLE[0].0, b"tr0ub4dor\ntr0ub4dor\n");
    write_file(CONSOLE[1].0, b"");
    with_disk(|| {
        bind_console();
        let secret = libr9::putenv("secret", b"x");
        expect(secret.is_ok(), "nothing to hide");
        let said = "new password for ann: \nthe same again: \n";
        capture("/boot/bin/passwd", &["ann"], b"").expect_error("", said, "");
        let script = b"echo `{cat /dev/user} $user $home `{pwd} $#secret\n\
            echo x >made; @{echo x >/n/disk/usr/no}\ncat /n/disk/adm/keys\nexit halt\n";
        let home = "/n/disk/usr/ann";
        let output = format!("profile\nann ann {home} {home} 0\n");
        let errors = format!(
            "{asked}rc: /n/disk/usr/no: permission denied\n\
             cat: /n/disk/adm/keys: permission denied\n"
        );
        capture(LOGIN, &["ann"], script).expect_error(&output, &errors, "ann: halt");
        let wrong = format!("{asked}login incorrect\n");
        for name in ["r9", "eve", "none", "adm"] {
            capture(LOGIN, &[name], script).expect_error("", &wrong, "login incorrect");
        }
        write_file(CONSOLE[0].0, b"tr0ub4dos\n");
        capture(LOGIN, &["ann"], script).expect_error("", &wrong, "login incorrect");
        in_child(libr9::RFNAMEG | libr9::RFFDG | libr9::RFENVG, || {
            write_file("/dev/user", b"ann");
            for command in ["login", "newuser", "passwd"] {
                let ran = capture(&format!("/boot/bin/{command}"), &["ann"], b"");
                expect(ran.status.starts_with("only the owner of the machine"), command);
            }
        });
    });
    check_pause(LOGIN);
    mount(&["-a", IMAGE], "tmpimage");
    let aside = Stat { name: "keys.~old", ..Stat::unchanged() };
    let is_cut = libr9::path_wstat("/mnt/adm/keys", &aside);
    is_cut.unwrap_or_else(|err| libr9::fail("/mnt/adm/keys", err));
    unmount();
    write_file(CONSOLE[0].0, b"tr0ub4dor\n");
    with_disk(|| {
        bind_console();
        capture("/boot/bin/passwd", &["-d", "r9"], b"").expect_ok("");
        capture(LOGIN, &["ann"], b"").expect_error("profile\n", asked, "");
    });
    let set_keys = |mode| {
        mount(&["-a", IMAGE], "tmpimage");
        let change = Stat { mode, ..Stat::unchanged() };
        let is_set = libr9::path_wstat("/mnt/adm/keys", &change);
        is_set.unwrap_or_else(|err| libr9::fail("/mnt/adm/keys", err));
        unmount();
    };
    set_keys(0o644);
    write_file(CONSOLE[0].0, b"tr0ub4dor\n");
    with_disk(|| {
        bind_console();
        let error = "others can have changed or read it: see diskfs(4)";
        let said = format!("{asked}login: /n/disk/adm/keys: {error}\n");
        capture(LOGIN, &["ann"], b"").expect_error("", &said, error);
    });
    let rename = |from: &str, name| {
        mount(&["-a", IMAGE], "tmpimage");
        let is_done = libr9::path_wstat(from, &Stat { name, ..Stat::unchanged() });
        is_done.unwrap_or_else(|err| libr9::fail(from, err));
        unmount();
    };
    rename("/mnt/adm/keys", "keys.~old");
    with_disk(|| {
        let error = "others can have changed or read it: see diskfs(4)";
        let said = format!("passwd: /n/disk/adm/keys: {error}\n");
        capture("/boot/bin/passwd", &["-d", "r9"], b"").expect_error("", &said, error);
    });
    set_keys(0o600);
    rename("/mnt/usr/ann", "other");
    write_file(CONSOLE[0].0, b"tr0ub4dor\n");
    with_disk(|| {
        bind_console();
        let error = "isn't a directory of that user's that can be seen: newuser(1)";
        let said = format!("{asked}login: /n/disk/usr/ann: {error}\n");
        capture(LOGIN, &["ann"], b"").expect_error("", &said, error);
    });
    rename("/mnt/usr/other", "ann");
    mount(&["-a", IMAGE], "tmpimage");
    capture("/boot/bin/mkdir", &["-p", "/mnt/usr/r9/lib"], b"").expect_ok("");
    write_file("/mnt/usr/r9/lib/profile", b"echo pwned >/n/disk/pwned\n");
    let taken = Stat { uid: "ann", gid: "ann", ..Stat::unchanged() };
    let is_taken = libr9::path_wstat("/mnt/usr/r9", &taken);
    is_taken.unwrap_or_else(|err| libr9::fail("/mnt/usr/r9", err));
    unmount();
    write_file(CONSOLE[0].0, b"battery staple\nbattery staple\n");
    with_disk(|| {
        bind_console();
        let said = "new password for r9: \nthe same again: \n";
        capture("/boot/bin/passwd", &["r9"], b"").expect_error("", said, "");
        let error = "is a directory of somebody else's: newuser(1)";
        let said = format!("{asked}login: /n/disk/usr/r9: {error}\n");
        capture(LOGIN, &["r9"], b"cat /dev/user\n").expect_error("", &said, error);
        expect(path_stat("/n/disk/pwned").is_err(), "the owner's shell ran another's profile");
    });
    mount(&["-a", IMAGE], "tmpimage");
    remove_all(&["/mnt/usr/r9/lib/profile", "/mnt/usr/r9/lib", "/mnt/usr/r9"]);
    unmount();
    remove_all(&CONSOLE.map(|(new, _)| new));
}

/// The pause after a wrong password is as long however many interrupts come.
fn check_pause(login: &str) {
    write_file(CONSOLE[0].0, b"tr0ub4dos\n");
    with_disk(|| {
        bind_console();
        let child = match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNOTEG) {
            Ok(libr9::Forked::Child) => {
                let _ = File::open("/dev/null", libr9::OWRITE).and_then(|null| null.dup_to(2));
                libr9::exec(login, &["ann"]);
                libr9::exits("no login")
            }
            Ok(libr9::Forked::Parent(pid)) => pid,
            Err(err) => libr9::fail("fork", err),
        };
        let is_tried = || {
            let processes = libr9::processes().unwrap_or_default();
            processes.iter().any(|process| process.parent == child)
        };
        while !is_tried() && !libr9::has_ended(child) {
            libr9::sleep(1);
        }
        let start = libr9::nsec();
        while !libr9::has_ended(child) {
            let group = File::open(&format!("/proc/{child}/notepg"), libr9::OWRITE);
            let _ = group.and_then(|group| group.write(b"interrupt"));
            libr9::sleep(50);
        }
        let ended = libr9::wait_for(child).unwrap_or_else(|err| libr9::fail("wait", err));
        expect(ended.status == "login incorrect", "an interrupt ends a try");
        expect(libr9::nsec() - start >= 2_000_000_000, "an interrupt ends the pause");
    });
}

/// `newuser` makes a user with a home that is theirs, and leaves nothing open to them.  It ends what a cut
/// has left.  `owner` is the host's owner.
fn check_new_user(owner: &str) {
    const NEWUSER: &str = "/boot/bin/newuser";
    let said = "ann can log in once passwd ann has set a password\n";
    let state = |path: &str| {
        let stat = path_stat(path).unwrap_or_else(|err| libr9::fail(path, err));
        (stat.mode & 0o777, stat.uid, stat.gid)
    };
    let is_right = || {
        let ours = (0o755, owner.into(), owner.into());
        expect(state("/n/disk/usr") == ours, "the directory of the homes is open");
        let theirs = |mode| (mode, "ann".into(), "ann".into());
        expect(state("/n/disk/usr/ann") == theirs(0o755), "the home isn't ann's");
        expect(state("/n/disk/usr/ann/tmp") == theirs(0o700), "the tmp isn't ann's alone");
        let list = read_file("/n/disk/adm/users");
        expect(list == b"1:adm:adm:\n2:r9:r9:\n3:ann:ann:\n", "the list has another line");
    };
    with_disk(|| {
        capture("/boot/bin/mkdir", &["/n/disk/usr"], b"").expect_ok("");
        capture(NEWUSER, &["ann"], b"").expect_ok(said);
        is_right();
        let refused = "newuser: ann: is a user already\n";
        capture(NEWUSER, &["ann"], b"").expect_error("", refused, "is a user already");
        for name in ["none", "adm", "a:b", ".a"] {
            let refused = format!("newuser: {name}: bad user name\n");
            capture(NEWUSER, &[name], b"").expect_error("", &refused, "bad user name");
        }
    });
    let change = |path: &str, stat: Stat| {
        libr9::path_wstat(path, &stat).unwrap_or_else(|err| libr9::fail(path, err));
    };
    for has_home in [false, true] {
        mount(&["-a", IMAGE], "tmpimage");
        if !has_home {
            remove_all(&["/mnt/usr/ann/tmp", "/mnt/usr/ann"]);
        }
        let list = format!("1:adm:adm:\n2:r9:r9:\n3:ann:ann:{owner}\n");
        write_file("/mnt/adm/users", list.as_bytes());
        let mode = libr9::DMDIR | 0o775;
        change("/mnt/usr", Stat { mode, gid: "ann", ..Stat::unchanged() });
        unmount();
        with_disk(|| {
            in_child(libr9::RFNAMEG, || {
                let is_adm = libr9::become_user("adm", "/", libr9::NAMESPACE, false);
                is_adm.unwrap_or_else(|(what, err)| libr9::fail(what, err));
                change("/n/disk/adm/users", Stat { name: "users.~old", ..Stat::unchanged() });
            });
            capture(NEWUSER, &["ann"], b"").expect_ok(said);
            is_right();
        });
    }

    with_disk(|| {
        capture("/boot/bin/mkdir", &["/n/disk/usr/bob"], b"").expect_ok("");
        let refused = "newuser: /n/disk/usr/bob: belongs to somebody else\n";
        let error = "belongs to somebody else";
        capture(NEWUSER, &["bob"], b"").expect_error("", refused, error);
        is_right();
        remove_all(&["/n/disk/usr/bob"]);
        let nobody =
            match libr9::fork(libr9::RFPROC | libr9::RFNAMEG | libr9::RFFDG | libr9::RFENVG) {
                Ok(libr9::Forked::Child) => {
                    write_file("/dev/user", b"none");
                    loop {
                        libr9::sleep(1000);
                    }
                }
                Ok(libr9::Forked::Parent(pid)) => pid,
                Err(err) => libr9::fail("fork", err),
            };
        let is_none =
            |pid| libr9::process(pid).is_ok_and(|one| one.is_some_and(|one| one.owner == "none"));
        while !is_none(nobody) && !libr9::has_ended(nobody) {
            libr9::sleep(1);
        }
        let error = "has a process that must end first: it can be that user's";
        let refused = format!("newuser: none: {error}\n");
        capture(NEWUSER, &["bob"], b"").expect_error("", &refused, error);
        write_file(&format!("/proc/{nobody}/ctl"), b"kill");
        expect(libr9::wait_for(nobody).is_ok(), "nobody was there");
        is_right();
    });
    let write_list = |list: &[u8]| {
        mount(&["-a", IMAGE], "tmpimage");
        write_file("/mnt/adm/users", list);
        unmount();
    };
    write_list(b"1:adm:adm:\n2:r9:r9:\n3:ann:ann:\n4:dev::bob\n");
    with_disk(|| {
        let refused = "newuser: dev: is a group of others already\n";
        capture(NEWUSER, &["dev"], b"").expect_error("", refused, "is a group of others already");
    });
    write_list(b"1:adm:adm:\n2:r9:r9:\n3:ann:ann:\n");
    with_disk(|| {
        is_right();
        in_child(libr9::RFNAMEG, || {
            let is_bound = libr9::path_bind("/tmp", "/n/disk", libr9::MREPL);
            is_bound.unwrap_or_else(|err| libr9::fail("/n/disk", err));
            let refused = "newuser: ann: is a user already\n";
            capture(NEWUSER, &["ann"], b"").expect_error("", refused, "is a user already");
        });
    });
}

/// `passwd` sets a password and takes it away, on a disk that lets only `adm` do that.  It asks until the
/// same is typed twice.  What it reads is a file in the console's place.
fn check_passwords() {
    const PASSWD: &str = "/boot/bin/passwd";
    let keys = || {
        mount(&["-a", IMAGE], "tmpimage");
        let stat = path_stat("/mnt/adm/keys").unwrap_or_else(|err| libr9::fail("keys", err));
        let is_adms = (stat.mode, &*stat.uid, &*stat.gid) == (0o600, "adm", "adm");
        expect(is_adms, "the passwords aren't adm's alone");
        let keys = alloc::string::String::from_utf8(read_file("/mnt/adm/keys"));
        unmount();
        keys.unwrap_or_default()
    };
    write_file(
        CONSOLE[0].0,
        b"short\ncorrect horsf\x7fe\ncorrect hors\ncorrect horse\ncorrect horse\n",
    );
    write_file(CONSOLE[1].0, b"");
    with_disk(|| {
        bind_console();
        let unknown = "passwd: ann: no such user\n";
        capture(PASSWD, &["ann"], b"").expect_error("", unknown, "no such user");
        let (first, again) = ("new password for r9: \n", "the same again: \n");
        let said = format!(
            "{first}a password has at least 8 bytes\n{first}{again}\
             these were not the same\n{first}{again}"
        );
        capture(PASSWD, &["r9"], b"").expect_error("", &said, "");
        let said = first;
        write_file(CONSOLE[0].0, b"another one\x03");
        capture(PASSWD, &["r9"], b"").expect_error("", said, "interrupted");
    });
    let set = keys();
    expect(password::check(&set, "r9", b"correct horse") == Ok(true), "the password doesn't do");
    expect(password::check(&set, "r9", b"another one") == Ok(false), "another password does");
    with_disk(|| capture(PASSWD, &["-d", "r9"], b"").expect_ok(""));
    expect(keys().is_empty(), "the password is still there");
    remove_all(&CONSOLE.map(|(new, _)| new));
}

/// Do `f` as the user `ann` with the disk at `/mnt`, by a mount of their own, where `diskfs` serves it with
/// `flags`.
fn as_ann(flags: &str, f: impl FnOnce()) {
    capture(DISKFS, &[flags, "disk", IMAGE], b"").expect_ok("");
    let perm = path_stat("/srv/disk").map(|stat| stat.mode & 0o777);
    let is_right = perm.is_ok_and(|perm| perm == if flags == "-s" { 0o666 } else { 0o600 });
    expect(is_right, "the wrong users can mount the disk");
    let server = File::open("/srv/disk", libr9::ORDWR);
    let server = server.unwrap_or_else(|err| libr9::fail("/srv/disk", err));
    remove_all(&["/srv/disk"]);
    in_child(libr9::RFNAMEG | libr9::RFFDG | libr9::RFENVG, || {
        let user = File::open("/dev/user", libr9::ORDWR);
        expect(user.is_ok_and(|user| user.write(b"ann").is_ok()), "not ann");
        let mounted = libr9::path_mount(&server, "/mnt", libr9::MREPL | libr9::MCREATE, None);
        expect(mounted.is_ok(), "ann mounts nothing");
        f();
    });
    drop(server);
    wait_for_end();
}

/// Commands do on a disk what they do in memory, when its root is open to all as `/tmp` is.  All of them take a minute or more on a
/// disk that is a file, so these are a few.
fn check_commands() {
    mount(&[IMAGE], "tmpimage");
    let open = Stat { mode: libr9::DMDIR | 0o777, ..Stat::unchanged() };
    libr9::path_wstat("/mnt", &open).unwrap_or_else(|err| libr9::fail("/mnt", err));
    commands::check_some_in("/mnt");
    let closed = Stat { mode: libr9::DMDIR | 0o755, ..Stat::unchanged() };
    libr9::path_wstat("/mnt", &closed).unwrap_or_else(|err| libr9::fail("/mnt", err));
    unmount();
    libr9::println!("diskfs: commands ok");
}

/// A disk with something wrong is not served until it is repaired.  Here that is a block in
/// use by nothing.  Nor is it repaired while its name is in `/srv`, or when
/// an inode is bad too, that of the free file 5.
fn check_repair() {
    let bitmap = 2 * BLOCK;
    let image = read_file(IMAGE);
    let at = image[bitmap..].iter().position(|&byte| byte == 0).unwrap_or(0);
    drop(image);
    let poke = |at: usize, byte| {
        let poked = File::open(IMAGE, libr9::OWRITE);
        let poked = poked.and_then(|file| file.write_at(&[byte], at as i64));
        poked.unwrap_or_else(|err| libr9::fail(IMAGE, err));
    };
    poke(bitmap + at, 1);
    let found = format!("diskfs: {IMAGE}: block {}: in use by nothing", 8 * at);
    fails(&[IMAGE], &format!("{found}\n"), "needs a repair: -r does it");
    let post = File::create("/srv/tmpimage", libr9::OWRITE, 0o600);
    post.map(drop).unwrap_or_else(|err| libr9::fail("/srv/tmpimage", err));
    fails(&["-r", IMAGE], "", "/srv has a server of that name already");
    remove_all(&["/srv/tmpimage"]);
    let in_use = 3 * BLOCK + 5 * 256 + 12;
    poke(in_use, 7);
    let bad = format!("diskfs: {IMAGE}: file 5: bad inode: cannot be repaired\n{found}\n");
    fails(&["-r", IMAGE], &bad, "file system damaged");
    poke(in_use, 0);
    let ran = capture(DISKFS, &["-r", IMAGE], b"");
    ran.expect_error("", &format!("{found}\ndiskfs: {IMAGE}: 1 repaired\n"), "");
    capture("/boot/bin/mount", &["/srv/tmpimage", "/mnt"], b"").expect_ok("");
    remove_all(&["/srv/tmpimage"]);
    unmount();
    check_settled();
    libr9::println!("diskfs: repair ok");
}

/// A file whose replacement was cut short has its name again after `-r`, and not without it.
fn check_settled() {
    mount(&[IMAGE], "tmpimage");
    write_file("/mnt/cut", b"old");
    write_file("/mnt/cut.~7.0", b"new");
    let aside = Stat { name: "cut.~old", ..Stat::unchanged() };
    libr9::path_wstat("/mnt/cut", &aside).unwrap_or_else(|err| libr9::fail("/mnt/cut", err));
    unmount();
    mount(&[IMAGE], "tmpimage");
    expect(path_stat("/mnt/cut").is_err(), "diskfs changed a name without -r");
    unmount();
    let said = format!("diskfs: {IMAGE}: cut: the old one, as the new one was cut short\n");
    capture(DISKFS, &["-r", IMAGE], b"").expect_error("", &said, "");
    capture("/boot/bin/mount", &["/srv/tmpimage", "/mnt"], b"").expect_ok("");
    remove_all(&["/srv/tmpimage"]);
    expect(read_file("/mnt/cut") == b"old", "a file that was put aside did not come back");
    remove_all(&["/mnt/cut", "/mnt/cut.~7.0"]);
    unmount();
}
