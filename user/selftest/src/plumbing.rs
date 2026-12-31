//! The checks of `plumber` and `plumb`: a message to a reader, to a program that is started for it,
//! and to nobody, one reader alone, and a second plumber after the first or at the same moment.
//! And what a plumber does when its processes are killed, or the files hang that it looks at.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use libr9::{File, Forked, OREAD, PLUMBER, Process, RFFDG, RFNAMEG, RFPROC};
use plumb::Message;

use crate::harness::{capture, expect, read_file, remove_all, try_read_file, write_file};
use crate::scripts::in_child;

const PLUMB: &str = "/boot/bin/plumb";
const PLUMBERD: &str = "/boot/bin/plumber";

const RULES: &str = "/tmp/plumbing";

/// The processes of a plumber that waits.
const OWN: usize = 4;

/// The rules: a file goes to `edit`, and `keep` and a word have a program keep that word in a file.
/// It reads as many bytes as the message for `this` has.
const TEXT: &str = "\
type is text
data matches '([a-z.]+):([0-9]+)'
arg isfile $1
data set $file
attr add addr=$2
plumb to edit

type is text
data matches 'keep ([a-z]+)'
data set $1
plumb to out
plumb client /boot/bin/dd -quiet 1 -if /mnt/plumb/out -of /tmp/kept -bs 24 -count 1

type is text
data is pour
plumb start /boot/bin/cat /dev/zero

type is text
data matches '/tmp/hung/.*'
arg isfile $0
plumb to edit

type is text
data is fail
plumb start /bin/nothing
";

pub fn check() {
    write_file(RULES, TEXT.as_bytes());
    write_file("/tmp/a.rs", b"");
    capture(PLUMB, &["a.rs:1"], b"").expect_error(
        "",
        "plumb: plumber: no plumber runs\n",
        "no plumber runs",
    );
    capture(PLUMBERD, &[RULES], b"").expect_ok("");
    let path = own_post();
    let again = capture(PLUMBERD, &[RULES], b"");
    expect(again.status == format!("{path} is there already"), "a second plumber runs");
    wait_for_rules();
    in_child(RFFDG | RFNAMEG, check_messages);
    check_kill_of_a_printer();
    let first = qid(&path);
    end();
    let refused = capture(PLUMB, &["a.rs:1"], b"");
    expect(!refused.status.is_empty(), "a plumber that ended takes a message");
    capture(PLUMBERD, &[RULES], b"").expect_ok("");
    expect(own_post() == path && qid(&path) != first, "a new post has the qid of an old one");
    wait_for_rules();
    check_end_of_the_reader();
    check_hung_looks();
    check_two_starts();
    remove_all(&[&own_post()]);
    check_name_of_another();
    remove_all(&[RULES, "/tmp/a.rs"]);
    libr9::println!("plumbing: ok");
}

fn check_messages() {
    mount();
    let one = format!("{PLUMBER}/one/edit");
    let open = || File::open(&one, OREAD);
    let edit = open().unwrap_or_else(|err| libr9::fail(&one, err));
    expect(open().is_err_and(|err| err == "file in use"), "two have the port for one");
    capture(PLUMB, &["-w", "/tmp", "-s", "me", "-a", "x='y z'", "a.rs:12"], b"").expect_ok("");
    let mut packed = [0; 1000];
    let len = edit.read(&mut packed).unwrap_or_else(|err| libr9::fail(&one, err));
    let message =
        Message::unpack(&packed[..len]).unwrap_or_else(|why| libr9::fail(&one, why.into()));
    let fields = [&message.src, &message.dst, &message.wdir, &message.kind, &message.data];
    expect(fields == [&b"me"[..], b"edit", b"/tmp", b"text", b"/tmp/a.rs"], "a wrong message");
    let attributes = ["x", "addr"].map(|name| message.attributes.get(name.as_bytes()));
    expect(attributes == [Some(&b"y z"[..]), Some(b"12")], "wrong attributes");
    drop(edit);

    let holder = match libr9::fork(RFPROC | RFFDG) {
        Ok(Forked::Parent(pid)) => pid,
        Ok(Forked::Child) => {
            let mut held = open();
            while held.is_err() {
                libr9::sleep(10);
                held = open();
            }
            libr9::sleep(100_000);
            libr9::exits("not killed")
        }
        Err(err) => libr9::fail("fork", err),
    };
    until("a port isn't taken", || open().is_err());
    control(holder, "kill");
    let _ = libr9::wait();
    until("a port stays taken after a kill", || open().is_ok());

    capture(PLUMB, &["-n", "-w", "/tmp", "a.rs:7"], b"")
        .expect_ok(&format!("{RULES}:1: fits\nto edit\nattr addr=7\ndata /tmp/a.rs\n"));
    check_nothing_takes("nothing");
    check_nothing_takes("b.rs:1");
    capture(PLUMB, &["-w", "/", "keep", "this"], b"").expect_ok("");
    until("a program didn't get its message", || {
        let kept = libr9::path_stat("/tmp/kept").is_ok().then(|| read_file("/tmp/kept"));
        kept.is_some_and(|kept| kept == b"plumb\nout\n/\ntext\n\n4\nthis")
    });
    remove_all(&["/tmp/kept"]);
    capture(PLUMB, &["fail"], b"").expect_ok("");
    until("a program that can't run isn't in the log", || log().contains("/bin/nothing: "));
}

/// A program is killed with its group in the middle of what it prints, and the plumber goes on.
fn check_kill_of_a_printer() {
    for _ in 0..3 {
        capture(PLUMB, &["pour"], b"").expect_ok("");
        let printer = || all().into_iter().find(|process| process.name == "cat");
        until("a program isn't started", || printer().is_some());
        libr9::sleep(50);
        let pid = printer().map_or(0, |process| process.pid);
        let group = File::open(&format!("/proc/{pid}/notepg"), libr9::OWRITE);
        let killed = group.and_then(|group| group.write(b"kill"));
        killed.unwrap_or_else(|err| libr9::fail("cat", err));
        until("a program goes on after a kill", || printer().is_none());
        check_nothing_takes("nothing");
    }
}

/// When a file server has stopped, the looks at its files are no more than four processes, also
/// after they were killed.  They end when it goes on.
fn check_hung_looks() {
    const HUNG: &str = "/tmp/hung";
    capture("/boot/bin/mkdir", &[HUNG], b"").expect_ok("");
    in_child(RFFDG | RFNAMEG, || {
        capture("/boot/bin/ramfs", &[HUNG], b"").expect_ok("");
        let servers = all().into_iter().filter(|process| process.name == "ramfs");
        let server = servers.map(|process| process.pid).max().unwrap_or(0);
        capture(PLUMBERD, &[RULES], b"").expect_ok("");
        wait_for_rules();
        control(server, "stop");
        for _ in 0..2 {
            for _ in 0..4 {
                match libr9::fork(RFPROC | RFFDG) {
                    Ok(Forked::Child) => {
                        let why = "the plumber's look at the files takes too long";
                        let errors = format!("plumb: plumber: {why}\n");
                        capture(PLUMB, &["/tmp/hung/x"], b"").expect_error("", &errors, why);
                        libr9::exits("")
                    }
                    Ok(Forked::Parent(_)) => {}
                    Err(err) => libr9::fail("fork", err),
                }
            }
            for _ in 0..4 {
                let is_told = libr9::wait().is_ok_and(|ended| ended.status.is_empty());
                expect(is_told, "a message for a server that hangs");
            }
            expect(plumbers().len() <= OWN + 4, "too many looks at files that hang");
        }
        control(server, "start");
        until("a look goes on when the server does", || plumbers().len() == OWN);
        check_nothing_takes("nothing");
        end();
    });
    remove_all(&[&own_post(), HUNG]);
}

/// The plumber ends when the process does that takes its requests, and nobody waits for ever.
fn check_end_of_the_reader() {
    control(reader_and_parent()[0], "kill");
    until("a plumber without requests goes on", || plumbers().is_empty());
}

/// The process that takes the requests, which is the only one that another waits for and so has a
/// parent, and that one.
fn reader_and_parent() -> [u64; 2] {
    let own = plumbers();
    let is_own = |pid| own.iter().any(|process| process.pid == pid);
    let mut readers = own.iter().filter(|process| is_own(process.parent));
    match (readers.next(), readers.next()) {
        (Some(reader), None) => [reader.pid, reader.parent],
        _ => libr9::fail("plumber", "which process takes the requests is not clear".into()),
    }
}

/// When another user has the name, the post has a number, and one plumber stays.  That ends when its
/// post is removed, also without the process that waits for the one that takes the requests.
fn check_name_of_another() {
    let user = libr9::own_user().unwrap_or_else(|err| libr9::fail("/dev/user", err));
    let name = format!("plumb.{user}");
    let path = format!("/srv/{name}");
    in_child(RFFDG | RFNAMEG | libr9::RFENVG, || {
        let posted = File::open("/dev/user", libr9::OWRITE)
            .and_then(|own| own.write(b"ann"))
            .and_then(|()| libr9::post_server(&File::pipe()?.0, &name, 0o600));
        posted.unwrap_or_else(|err| libr9::fail(&path, err));
    });
    check_two_starts();
    expect(own_post().starts_with(&format!("{path}.")), "a plumber has another user's name");
    capture(PLUMBERD, &[RULES], b"").expect_ok("");
    wait_for_rules();
    control(reader_and_parent()[1], "kill");
    remove_all(&[&own_post()]);
    until("a plumber without a post goes on", || plumbers().is_empty());
    let why = "the plumber in /srv is another user's";
    let errors = format!("plumb: plumber: {why}\n");
    capture(PLUMB, &["nothing"], b"").expect_error("", &errors, why);
    remove_all(&[&path]);
}

/// Of two that are started at the same moment one stays, also when there is a post of one that
/// ended.
fn check_two_starts() {
    for round in 0..4 {
        for _ in 0..2 {
            match libr9::fork(RFPROC | RFFDG) {
                Ok(Forked::Child) => {
                    capture(PLUMBERD, &[RULES], b"");
                    libr9::exits("")
                }
                Ok(Forked::Parent(_)) => {}
                Err(err) => libr9::fail("fork", err),
            }
        }
        for _ in 0..2 {
            let _ = libr9::wait();
        }
        until("two plumbers run", || plumbers().len() == OWN);
        own_post();
        check_nothing_takes("nothing");
        end();
        if round % 2 == 0 {
            remove_all(&[&own_post()]);
        }
    }
}

fn check_nothing_takes(data: &str) {
    let why = "no rule for this message";
    let errors = format!("plumb: plumber: {why}\n");
    capture(PLUMB, &["-w", "/tmp", data], b"").expect_error("", &errors, why);
}

/// The rules are read after the command has ended.
fn wait_for_rules() {
    in_child(RFFDG | RFNAMEG, || {
        mount();
        until("the rules aren't read", || log().contains("rules: good"));
    });
}

fn mount() {
    libr9::mount_plumber().unwrap_or_else(|err| libr9::fail("plumber", err));
}

fn log() -> String {
    String::from_utf8_lossy(&read_file(&format!("{PLUMBER}/log"))).into()
}

fn own_post() -> String {
    let (mut own, _) = libr9::plumber_posts().unwrap_or_else(|err| libr9::fail("/srv", err));
    expect(own.len() == 1, "not one post of a plumber");
    own.remove(0)
}

fn qid(path: &str) -> u64 {
    libr9::path_stat(path).unwrap_or_else(|err| libr9::fail(path, err)).qid.path
}

/// End the plumber, which keeps its post.
fn end() {
    until("a plumber has other processes", || plumbers().len() == OWN);
    plumbers().iter().for_each(|process| control(process.pid, "kill"));
    until("a plumber goes on after a kill", || plumbers().is_empty());
}

fn all() -> Vec<Process> {
    libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err))
}

fn plumbers() -> Vec<Process> {
    all().into_iter().filter(|process| process.name == "plumber").collect()
}

fn control(pid: u64, message: &str) {
    let control = File::open(&format!("/proc/{pid}/ctl"), libr9::OWRITE);
    let _ = control.and_then(|control| control.write(message.as_bytes()));
}

/// Wait up to ten seconds until `is_so`, and else print what the plumber says.
#[track_caller]
fn until(what: &str, mut is_so: impl FnMut() -> bool) {
    for _ in 0..200 {
        if is_so() {
            return;
        }
        libr9::sleep(50);
    }
    if let Ok(log) = try_read_file(&format!("{PLUMBER}/log")) {
        libr9::eprintln!("{}", String::from_utf8_lossy(&log));
    }
    expect(false, what);
}
