//! The checks of `plumber` and `plumb`: a message to a reader, to a program that is started for it,
//! and to nobody, one reader alone, and a second plumber after the first.

use alloc::format;
use alloc::string::String;

use libr9::{File, Forked, OREAD, PLUMBER, RFFDG, RFNAMEG, RFPROC};
use plumb::Message;

use crate::harness::{capture, expect, read_file, remove_all, try_read_file, write_file};
use crate::scripts::in_child;

const PLUMB: &str = "/boot/bin/plumb";
const PLUMBERD: &str = "/boot/bin/plumber";

const RULES: &str = "/tmp/plumbing";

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
    let first = qid(&path);
    end(&path);
    let refused = capture(PLUMB, &["a.rs:1"], b"");
    expect(!refused.status.is_empty(), "a plumber that ended takes a message");
    capture(PLUMBERD, &[RULES], b"").expect_ok("");
    expect(own_post() == path && qid(&path) != first, "a new post has the qid of an old one");
    wait_for_rules();
    end(&path);
    remove_all(&[&path, RULES, "/tmp/a.rs"]);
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
    kill(holder);
    let _ = libr9::wait();
    until("a port stays taken after a kill", || open().is_ok());

    capture(PLUMB, &["-n", "-w", "/tmp", "a.rs:7"], b"")
        .expect_ok(&format!("{RULES}:1: fits\nto edit\nattr addr=7\ndata /tmp/a.rs\n"));
    for (word, why) in
        [("nothing", "no rule for this message"), ("b.rs:1", "no rule for this message")]
    {
        let errors = format!("plumb: plumber: {why}\n");
        capture(PLUMB, &["-w", "/tmp", word], b"").expect_error("", &errors, why);
    }
    capture(PLUMB, &["-w", "/", "keep", "this"], b"").expect_ok("");
    until("a program didn't get its message", || {
        let kept = libr9::path_stat("/tmp/kept").is_ok().then(|| read_file("/tmp/kept"));
        kept.is_some_and(|kept| kept == b"plumb\nout\n/\ntext\n\n4\nthis")
    });
    remove_all(&["/tmp/kept"]);
    capture(PLUMB, &["fail"], b"").expect_ok("");
    until("a program that can't run isn't in the log", || log().contains("/bin/nothing: "));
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

/// End the plumber, all of whose processes have its name.
fn end(path: &str) {
    let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
    let own = processes.iter().filter(|process| process.name.contains("plumber"));
    expect(own.map(|process| kill(process.pid)).count() == 2, "a plumber has not two processes");
    until("a plumber that was killed serves", || {
        if let Ok(Forked::Child) = libr9::fork(RFPROC | RFFDG | RFNAMEG) {
            libr9::exits(if libr9::mount_plumber_at(path).is_ok() { "served" } else { "" })
        }
        libr9::wait().is_ok_and(|ended| ended.status.is_empty())
    });
}

fn kill(pid: u64) {
    let control = File::open(&format!("/proc/{pid}/ctl"), libr9::OWRITE);
    let _ = control.and_then(|control| control.write(b"kill"));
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
