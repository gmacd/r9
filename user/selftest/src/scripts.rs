//! The checks of what a shell needs of the kernel: scripts, a process that changes its
//! own groups, a union for `/bin`, the fork of a large program, the stat of a kernel
//! file, and a seek from the end.  Each prints a line, and leaves nothing in `/tmp`.

use alloc::{format, vec, vec::Vec};

use libr9::{File, Forked, last_error, path_stat};

use crate::harness::{capture, expect, read_file, remove_all, write_file, write_program};

const ECHO: &str = "/boot/bin/echo";

/// Run every check.
pub fn check() {
    check_run();
    check_refused();
    check_groups();
    check_union();
    check_large_fork();
    check_shrunk_fork();
    check_console_stat();
    check_seek_end();
}

/// Run `f` in a child, which shares every group with this process but the ones `flags`
/// says, and wait for it to return.
#[track_caller]
pub fn in_child(flags: u64, f: impl FnOnce()) {
    match libr9::fork(libr9::RFPROC | flags) {
        Ok(Forked::Child) => {
            f();
            libr9::exits("ok")
        }
        Ok(Forked::Parent(_)) => {}
        Err(err) => libr9::fail("fork", err),
    }
    expect(libr9::wait().is_ok_and(|ended| ended.status == "ok"), "a child failed");
}

/// `echo` as an interpreter shows what it was given: the script's path as it was typed
/// and the arguments after it, and a `-n` in the first line comes before them.
fn check_run() {
    write_program("/tmp/plain", format!("#!{ECHO}\nnot read\n").as_bytes());
    write_program("/tmp/flag", format!("#! {ECHO}  -n \n").as_bytes());
    capture("/tmp/plain", &[], b"").expect_ok("/tmp/plain\n");
    capture("/tmp/plain", &["one", "", "two three"], b"").expect_ok("/tmp/plain one  two three\n");
    capture("/tmp/flag", &["one"], b"").expect_ok("/tmp/flag one");
    libr9::path_chdir("/tmp").unwrap_or_else(|err| libr9::fail("/tmp", err));
    capture("./plain", &["one"], b"").expect_ok("./plain one\n");
    libr9::path_chdir("/").unwrap_or_else(|err| libr9::fail("/", err));
    remove_all(&["/tmp/flag"]);
    libr9::println!("scripts: run ok");
}

/// A script that cannot run is refused, and this process goes on as it was.
fn check_refused() {
    const BAD_HEADER: &str = "exec header invalid";
    let long = format!("#!{ECHO} {}\n", "x".repeat(256));
    let cases = [
        ("#!/tmp/plain\n", BAD_HEADER),
        ("#! \n", BAD_HEADER),
        ("#!/boot/bin/echo", BAD_HEADER),
        (&long, BAD_HEADER),
        ("#!/tmp/none\n", "file does not exist"),
    ];
    for (text, err) in cases {
        write_program("/tmp/bad", text.as_bytes());
        libr9::exec("/tmp/bad", &["one"]);
        expect(last_error() == err, "a bad script gave the wrong error");
    }
    remove_all(&["/tmp/bad", "/tmp/plain"]);
    libr9::println!("scripts: refused ok");
}

fn is_there(path: &str) -> bool {
    path_stat(path).is_ok()
}

/// Change the running process's groups as `flags` says.
#[track_caller]
fn change(flags: u64) {
    expect(libr9::change_groups(flags).is_ok(), "the groups did not change");
}

/// A process that shares its groups with this one leaves each with the flag for it, and
/// what it does then is not seen here, though without the flag it is.
fn check_groups() {
    let bind = || {
        let bound = libr9::path_bind("/dev", "/mnt", libr9::MREPL);
        expect(bound.is_ok() && is_there("/mnt/null"), "a bind failed");
    };
    in_child(0, bind);
    expect(is_there("/mnt/null"), "a shared name space did not have the bind");
    let unbound = libr9::path_unmount(None, "/mnt");
    unbound.unwrap_or_else(|err| libr9::fail("/mnt", err));
    write_file("/tmp/note", b"note");
    in_child(0, || {
        change(libr9::RFNAMEG);
        expect(is_there("/tmp/note"), "a copied name space lost a mount");
        bind();
    });
    expect(!is_there("/mnt/null"), "a bind after RFNAMEG was seen");
    in_child(0, || {
        change(libr9::RFCNAMEG);
        expect(!is_there("/tmp/note") && is_there("/dev/null"), "a clean name space was not");
    });
    expect(is_there("/tmp/note"), "RFCNAMEG was not for its caller only");

    let put = |value: &str| expect(libr9::putenv("group", value.as_bytes()).is_ok(), "no variable");
    let is_set = |value: &str| {
        libr9::getenv("group", &mut [0; 16]).is_ok_and(|bytes| bytes == value.as_bytes())
    };
    put("old");
    in_child(0, || {
        change(libr9::RFENVG);
        expect(is_set("old"), "a copied environment lost a variable");
        put("new");
    });
    expect(is_set("old"), "a variable after RFENVG was seen");
    in_child(0, || {
        change(libr9::RFCENVG);
        expect(!is_there("/env/group"), "a clean environment had a variable");
        put("new");
    });
    expect(is_set("old"), "RFCENVG was not for its caller only");

    let file = File::open("/tmp/note", libr9::OREAD);
    let file = file.unwrap_or_else(|err| libr9::fail("/tmp/note", err));
    let copy = file.dup().unwrap_or_else(|err| libr9::fail("dup", err));
    in_child(0, || {
        change(libr9::RFFDG);
        drop(copy);
    });
    in_child(0, || {
        change(libr9::RFCFDG);
        expect(file.stat().is_err(), "a clean descriptor group had a file");
    });
    expect(file.stat().is_ok(), "a close after RFFDG or RFCFDG was seen");
    drop(file);
    let refused = [libr9::RFNOWAIT, libr9::RFNAMEG | libr9::RFCNAMEG, libr9::RFFDG | 1 << 14];
    for flags in refused {
        let is_refused = libr9::change_groups(flags).is_err_and(|err| err == "bad flags");
        expect(is_refused, "bad flags were taken");
    }
    remove_all(&["/tmp/note", "/env/group"]);
    libr9::println!("scripts: groups ok");
}

/// A directory after another on `/bin` is looked in by an exec and listed, a name in both
/// is the first one's, and a file is made only where the bind says so.
fn check_union() {
    let made = File::create("/tmp/bin", libr9::OREAD, libr9::DMDIR | 0o755);
    made.map(drop).unwrap_or_else(|err| libr9::fail("/tmp/bin", err));
    write_program("/tmp/bin/own", format!("#!{ECHO}\n").as_bytes());
    write_file("/tmp/bin/echo", b"no program");
    in_child(libr9::RFNAMEG, || {
        let bind = |new, how| {
            let bound = libr9::path_bind(new, "/bin", how);
            bound.unwrap_or_else(|err| libr9::fail(new, err));
        };
        bind("/boot/bin", libr9::MREPL);
        bind("/tmp/bin", libr9::MAFTER);
        capture("/bin/own", &["one"], b"").expect_ok("/bin/own one\n");
        capture("/bin/echo", &["one"], b"").expect_ok("one\n");
        let listed = capture("/bin/ls", &["-p", "/bin"], b"").output;
        let count = |name| listed.lines().filter(|line| *line == name).count();
        expect((count("own"), count("echo"), count("ls")) == (1, 2, 1), "a union listed wrong");

        let create = || File::create("/bin/new", libr9::OWRITE, 0o644).map(drop);
        expect(create().is_err(), "a file was made in a union with no place for it");
        expect(libr9::path_unmount(Some("/tmp/bin"), "/bin").is_ok(), "an unmount failed");
        bind("/tmp/bin", libr9::MAFTER | libr9::MCREATE);
        expect(create().is_ok() && is_there("/bin/new"), "a file was not made in a union");
    });
    expect(is_there("/tmp/bin/new"), "a file was made in the wrong place");
    remove_all(&["/tmp/bin/new", "/tmp/bin/echo", "/tmp/bin/own", "/tmp/bin"]);
    libr9::println!("scripts: union ok");
}

/// The bytes a large program has.
const LARGE: usize = 4 * 1024 * 1024;

/// The bytes of a page, one of which is enough to tell it from the others.
const PAGE: usize = 4096;

/// A program with 4 MiB of data forks, the child has each page of it, and what either
/// writes the other does not see.
fn check_large_fork() {
    in_child(0, || {
        let mut data: Vec<u32> = vec![0; LARGE / 4];
        let fill = |data: &mut [u32], from: u32| {
            data.iter_mut().step_by(PAGE / 4).zip(from..).for_each(|(word, n)| *word = n);
        };
        let holds = |data: &[u32], from: u32| {
            data.iter().step_by(PAGE / 4).zip(from..).all(|(&word, n)| word == n)
        };
        fill(&mut data, 1);
        in_child(0, || {
            expect(holds(&data, 1), "a fork lost a page");
            fill(&mut data, 5000);
            expect(holds(&data, 5000), "a page was not the child's own");
        });
        expect(holds(&data, 1), "a child wrote to its parent");
    });
    libr9::println!("scripts: large fork ok");
}

/// The bytes a program gives back before it forks: their empty tables have more entries
/// than one piece of the kernel's copy looks at.
const SHRUNK: isize = 40 * 1024 * 1024;

/// A program that was large, and has a page above and below what it gave back, forks and
/// its child has both.
fn check_shrunk_fork() {
    in_child(0, || {
        let below: Vec<u32> = vec![0x5a5a; PAGE / 4];
        let grown = libr9::sbrk(SHRUNK).is_some() && libr9::sbrk(-SHRUNK).is_some();
        expect(grown, "the program did not grow and shrink");
        let above = core::array::from_fn::<u32, 16, _>(|i| i as u32);
        in_child(0, || {
            let above = core::hint::black_box(&above);
            let is_whole = below.iter().all(|&word| word == 0x5a5a)
                && above.iter().zip(0..).all(|(&word, i)| word == i);
            expect(is_whole, "a fork of a shrunk program lost a page");
        });
    });
    libr9::println!("scripts: shrunk fork ok");
}

/// The console says what it is, by its path and as a descriptor.
fn check_console_stat() {
    let line = "--rw-rw-rw- c 0 r9 r9       0 Jan  1 00:00 /dev/cons\n";
    capture("/boot/bin/ls", &["-l", "/dev/cons"], b"").expect_ok(line);
    let console = File::open("/dev/cons", libr9::OREAD).and_then(|file| file.stat());
    expect(console.is_ok_and(|stat| stat.ty == u16::from(b'c')), "the console has another type");
    let dir = path_stat("/env").map(|stat| (stat.ty, stat.mode));
    expect(dir == Ok((b'e'.into(), libr9::DMDIR | 0o700)), "/env has the wrong mode");
    libr9::println!("scripts: stat ok");
}

/// A seek from the end of a file finds what was appended since the last one.
fn check_seek_end() {
    write_file("/tmp/log", b"one\n");
    let open = || File::open("/tmp/log", libr9::OWRITE);
    let appended = open().and_then(|file| {
        let first = file.seek(0, libr9::SEEK_END)?;
        file.write(b"two\n")?;
        open()?.write_at(b"three\n", 8)?;
        Ok((first, file.seek(-6, libr9::SEEK_END)?))
    });
    expect(appended == Ok((4, 8)), "a seek went to the wrong place");
    expect(read_file("/tmp/log") == b"one\ntwo\nthree\n", "an append went to the wrong place");
    let refused = File::open("/dev/cons", libr9::OREAD).and_then(|f| f.seek(0, libr9::SEEK_END));
    expect(refused.is_err_and(|err| err == "unsupported"), "the console has an end");
    remove_all(&["/tmp/log"]);
    libr9::println!("scripts: seek ok");
}
