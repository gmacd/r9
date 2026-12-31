//! The check of `rc`: scripts whose children, pipes and files are the kernel's.  What the
//! language does is tested where the `rc` crate is.

use alloc::string::String;

use libr9::Forked;

use crate::harness::{capture, expect, read_file, remove_all, write_file};

const RC: &str = "/boot/bin/rc";

/// Run the scripts in `/tmp`, with the programs that `$path` finds in `/boot/bin`, from a
/// child, whose environment keeps what they set.
pub fn check() {
    let forked = libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFENVG);
    match forked.unwrap_or_else(|err| libr9::fail("fork", err)) {
        Forked::Child => {
            check_all();
            libr9::exits("")
        }
        Forked::Parent(_) => {
            let is_well = libr9::wait().is_ok_and(|ended| ended.status.is_empty());
            expect(is_well, "the check of rc failed");
        }
    }
    libr9::println!("rc: ok");
}

fn check_all() {
    libr9::putenv("path", b"/boot/bin").unwrap_or_else(|err| libr9::fail("path", err));
    write_file("/tmp/rc-words", b"one\ntwo\nthree\n");
    check_commands();
    check_descriptors();
    check_children();
    check_limits();
    check_state();
    check_files();
    remove_all(&["/tmp/rc-words"]);
}

/// Expect that a shell which runs these scripts one after another prints what is beside
/// each, says nothing else and succeeds.
#[track_caller]
fn expect_outputs(rows: &[(&str, &str)]) {
    let scripts: String = rows.iter().flat_map(|row| [row.0, "\n"]).collect();
    let output: String = rows.iter().map(|row| row.1).collect();
    write_file("/tmp/rc-all", scripts.as_bytes());
    capture(RC, &["/tmp/rc-all", "first", "second"], b"input\n").expect_ok(&output);
    remove_all(&["/tmp/rc-all"]);
}

/// Expect of `script` this output, these diagnostics and this status.
#[track_caller]
fn expect_all(script: &str, output: &str, errors: &str, status: &str) {
    capture(RC, &["-c", script], b"").expect_error(output, errors, status);
}

/// Programs, their statuses, and the control flow.
fn check_commands() {
    expect_outputs(&[
        ("echo a 'b  c' $2 $#*", "a b  c second 2\n"),
        ("/boot/bin/echo a; cat", "a\ninput\n"),
        ("cat /tmp/none >[2]/dev/null; echo $status", "file does not exist\n"),
        ("for(i in a b) for(j in 1 2) echo $i^$j", "a1\na2\nb1\nb2\n"),
        ("x=(a b c); while(! ~ $#x 0) {echo $#x; x=$x(2-)}", "3\n2\n1\n"),
        ("switch(rc.rs){case *.c; echo c; case *.rs; echo rust}", "rust\n"),
        ("if(grep -s two /tmp/rc-words) echo in\nif not echo out", "in\n"),
        ("grep four /tmp/rc-words && echo in || echo out", "out\n"),
        ("cd /tmp; echo rc-w* /boot/bin/ec?o", "rc-words /boot/bin/echo\n"),
    ]);
    expect_all("nothing", "", "rc: nothing: file does not exist\n", "file does not exist");
    expect_all(
        "/tmp/rc-words",
        "",
        "rc: /tmp/rc-words: file is not executable\n",
        "file is not executable",
    );
    expect_all(
        "chmod +x /tmp/rc-words; /tmp/rc-words",
        "",
        "rc: /tmp/rc-words: load: the file ends early\n",
        "load: the file ends early",
    );
    expect_all(
        "cd /tmp/none",
        "",
        "rc: cd: /tmp/none: file does not exist\n",
        "/tmp/none: file does not exist",
    );
    expect_all("echo a\necho )", "a\n", "rc: line 2: unexpected )\n", "line 2: unexpected )");
}

/// Pipes, redirections, and here documents.
fn check_descriptors() {
    expect_outputs(&[
        ("cat /tmp/rc-words | grep t | sed s/t/T/ | wc -l", "      2 \n"),
        ("ls /boot/bin | grep '/rc$'", "/boot/bin/rc\n"),
        (
            "cat /tmp/none |[2] sed 's/.*none/none/'; echo $status",
            "none: file does not exist\nfile does not exist|\n",
        ),
        (
            "{echo a; echo b >[1=2]} >/tmp/rc-x >[2=1]; cat /tmp/rc-x; echo c >>/tmp/rc-x; wc -l </tmp/rc-x",
            "a\nb\n      3 \n",
        ),
        ("echo longer >/tmp/rc-x; echo a >/tmp/rc-x; cat /tmp/rc-x", "a\n"),
        ("x=(a b); cat <<E | sed s/a/A/\n$x $1\n$x^c\nE\n", "A b first\nA bc\n"),
        ("cat <<'E'\n$x\nE\n", "$x\n"),
        ("cat <{echo a} <{echo b}", "a\nb\n"),
        (
            "cat /tmp/rc-words > >{sed 1q >/tmp/rc-x}; wait; cat /tmp/rc-x; echo x | cat /fd/0",
            "one\nx\n",
        ),
        ("x=`{cat /tmp/rc-words}; echo $#x $x(3)", "3 three\n"),
        (
            "x=abcdefgh; for(i in 1 2 3 4 5 6 7) x=$x^$x; x=($x $x $x $x); cat <<E | wc -c\n$x $x $x\n$x $x $x\n$x $x $x\nE\n",
            "  36900 \n",
        ),
        (
            "for(i in 1 2 3 4 5 6 7 8 9) x=`{~ <{} b | ~ a a | ~ a b}; echo $i $status",
            "9 no match||no match\n",
        ),
    ]);
    remove_all(&["/tmp/rc-x"]);
}

/// Subshells, commands with `&`, and children that are killed.
fn check_children() {
    expect_outputs(&[
        ("x=1; @ {x=2; cd /; echo $x}; echo $x", "2\n1\n"),
        ("{echo a; exit b} >/tmp/rc-x &\nwait $apid; echo $status; cat /tmp/rc-x", "b\na\n"),
        ("echo a >/tmp/rc-x &\necho b >/tmp/rc-y &\nwait; cat /tmp/rc-x /tmp/rc-y", "a\nb\n"),
        ("cat &\nwait $apid; cat", "input\n"),
        ("{echo '@ echo kill >/proc/99999999/ctl'; echo 'echo on'} | rc >[2]/dev/null", "on\n"),
        ("while() {} &\necho kill >/proc/$apid/ctl; wait $apid; echo $status", "killed\n"),
        (
            "fn sigint {echo caught}; echo -n interrupt >/proc/$pid/note; echo on; fn sigint",
            "caught\non\n",
        ),
    ]);
    expect_all("echo -n interrupt >/proc/$pid/note; echo no", "", "", "interrupt");
    expect_all("rfork s; echo -n hangup >/proc/$pid/notepg; echo no", "", "", "hangup");
    expect_all(
        "fn f {if(~ a a) {eval f}}; f; echo no",
        "",
        "rc: commands nested too deeply\n",
        "commands nested too deeply",
    );
    expect_outputs(&[("rfork n; bind /boot/bin /tmp; ls /tmp/rc", "/tmp/rc\n")]);
    remove_all(&["/tmp/rc-x", "/tmp/rc-y"]);
}

/// Pipes that functions and scripts get by name, and more children than there can be
/// processes.
fn check_limits() {
    expect_outputs(&[
        ("fn f {x=`{cat $1}; echo $x}; f <{echo a}", "a\n"),
        ("rc -c 'echo b | cat; cat $1' <{echo a}", "b\na\n"),
        ("x=(a a a a a a a a); x=($x $x $x $x $x $x $x $x)", ""),
        ("fn rc {}", ""),
        ("for(i in $x) {{} &; while(. /proc/$apid/status >[2]/dev/null) {}}", ""),
        ("fn rc; wait; echo $#x", "64\n"),
    ]);
}

/// Functions and the environment, here and in a shell that this one starts.
fn check_state() {
    expect_outputs(&[
        ("fn f {echo f $*}; f a | cat; fn f; whatis f >[2]/dev/null || echo gone", "f a\ngone\n"),
        ("fn f {echo $x; x=c}; x=(a b); f; rc -c 'f; echo $#x'; echo $x", "a b\nc\n1\nc\n"),
        (
            "x=(a b); y=c; y=() cat /env/x | sed 's/\x01/,/'; @ {x=d}; cat /env/x | wc -c; x=(); cat /env/x >[2]/dev/null || echo gone",
            "a,b\n      3 \ngone\n",
        ),
        ("exec echo $pid >/tmp/rc-x; echo no", ""),
    ]);
    expect(!read_file("/tmp/rc-x").is_empty(), "rc has no pid");
    remove_all(&["/tmp/rc-x"]);
}

/// Scripts in files, one that reads another, and standard input.
fn check_files() {
    write_file("/tmp/rc-a", b"echo a $*\n. /tmp/rc-b x\ng $y\nexit done\n");
    write_file("/tmp/rc-b", b"echo b $*\nfn g {echo g $*}\ny=(1 2)\n");
    capture(RC, &["/tmp/rc-a", "p", "q"], b"").expect_error("a p q\nb x\ng 1 2\n", "", "done");
    capture(RC, &[], b"echo a\n{echo b\necho c}\n").expect_ok("a\nb\nc\n");
    capture(RC, &["-ex"], b"echo a\ngrep b /dev/null\necho c\n").expect_error(
        "a\n",
        "echo a\ngrep b /dev/null\n",
        "no matches",
    );
    capture(RC, &[], b"echo a\necho )\necho b\n").expect_error(
        "a\n",
        "rc: line 2: unexpected )\n",
        "line 2: unexpected )",
    );
    write_file("/tmp/rc-b", b"echo a\necho b </tmp/none\necho next\n");
    capture(RC, &["/tmp/rc-b"], b"").expect_error(
        "a\n",
        "rc: /tmp/none: file does not exist\n",
        "file does not exist",
    );
    remove_all(&["/tmp/rc-a", "/tmp/rc-b"]);
}
