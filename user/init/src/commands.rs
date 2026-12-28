//! The checks of the commands of `/boot/bin` that read their input with
//! [`libr9::each_input`], now only `wc`.  Each check works in `/tmp`, the ramfs
//! that [`ramfs::check`] mounts, and leaves nothing there behind.

use super::*;

/// The files the checks make in `/tmp`, which are removed once they are done.
const WC_FILES: [&str; 3] = ["/tmp/wc-a", "/tmp/wc-b", "/tmp/wc-nonl"];

/// Run every check, then print the line that says the commands are well.
pub fn check() {
    check_wc();
    libr9::println!("wc: ok");
}

/// End init, saying that `what` went wrong, unless `is_right`.
fn expect(is_right: bool, what: &str) {
    if !is_right {
        libr9::eprintln!("init: commands: {what}");
        libr9::exits("init: a check of a command failed");
    }
}

/// Make the file `path` with `data` in it.
fn write_file(path: &str, data: &[u8]) {
    let made = libr9::create(path, libr9::OWRITE, 0o644);
    let is_written = made.is_some_and(|fd| libr9::write_all(fd, data) && libr9::close(fd));
    expect(is_written, "a file was not written");
}

/// `wc` counts one file, two files with their total, standard input, a file
/// that is not there among files that are, a file with no last newline, and
/// the `-l` flag on its own.
fn check_wc() {
    write_file("/tmp/wc-a", b"one two\n");
    write_file("/tmp/wc-b", b"three\nfour five six\n");
    write_file("/tmp/wc-nonl", b"one two\nthree");
    check_wc_one_file();
    check_wc_two_files();
    check_wc_stdin();
    check_wc_missing();
    check_wc_no_final_newline();
    check_wc_lines_flag();
    for path in WC_FILES {
        expect(libr9::remove(path), "a remove failed");
    }
}

/// `wc` of one file gives its lines, words and bytes, each right-aligned in
/// seven columns and followed by a space, then the name.
fn check_wc_one_file() {
    let mut buf = [0; PS_BUF_LEN];
    let (text, _) = output_of("/boot/bin/wc", &["/tmp/wc-a"], &mut buf);
    expect(text == "      1       2       8 /tmp/wc-a\n", "wc counted one file wrong");
}

/// `wc` of two files gives each one's counts and then the sums under the name
/// `total`.
fn check_wc_two_files() {
    let mut buf = [0; PS_BUF_LEN];
    let (text, _) = output_of("/boot/bin/wc", &["/tmp/wc-a", "/tmp/wc-b"], &mut buf);
    expect(
        text == "      1       2       8 /tmp/wc-a\n      2       4      20 /tmp/wc-b\n      3       6      28 total\n",
        "wc did not count two files and their total",
    );
}

/// `wc` of standard input gives the counts with no name after them.
fn check_wc_stdin() {
    let mut buf = [0; PS_BUF_LEN];
    let text = run_wc_with_stdin("", b"one two\n", &mut buf);
    expect(text == "      1       2       8 \n", "wc counted standard input wrong");
}

/// A file that is not there is reported and the files around it are still
/// counted, and the status is that error.
fn check_wc_missing() {
    let mut buf = [0; PS_BUF_LEN];
    let paths = ["/tmp/wc-a", "/tmp/wc-missing", "/tmp/wc-b"];
    let (text, _) = output_with_status("/boot/bin/wc", &paths, "file does not exist", &mut buf);
    expect(
        text == "      1       2       8 /tmp/wc-a\n      2       4      20 /tmp/wc-b\n      3       6      28 total\n",
        "wc did not carry on past a missing file",
    );
}

/// A last line with no newline is counted like any other, so the words run to
/// the end of the file.
fn check_wc_no_final_newline() {
    let mut buf = [0; PS_BUF_LEN];
    let (text, _) = output_of("/boot/bin/wc", &["/tmp/wc-nonl"], &mut buf);
    expect(text == "      1       3      13 /tmp/wc-nonl\n", "wc counted a last line wrong");
}

/// With `-l` alone `wc` gives only the lines.
fn check_wc_lines_flag() {
    let mut buf = [0; PS_BUF_LEN];
    let (text, _) = output_of("/boot/bin/wc", &["-l", "/tmp/wc-b"], &mut buf);
    expect(text == "      2 /tmp/wc-b\n", "wc gave more than the lines with -l");
}

/// Run `wc` with no operands, `data` on its descriptor 0 and its descriptor 1
/// caught, check that it exits with `want`, and return what it wrote.
fn run_wc_with_stdin<'a>(want: &str, data: &[u8], buf: &'a mut [u8; PS_BUF_LEN]) -> &'a str {
    let Some((in_r, in_w)) = libr9::pipe() else {
        libr9::exits("init: the stdin pipe of wc failed")
    };
    let Some((out_r, out_w)) = libr9::pipe() else {
        libr9::exits("init: the stdout pipe of wc failed")
    };
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            let ready = libr9::dup(in_r, 0).is_some()
                && libr9::close(in_r)
                && libr9::dup(out_w, 1).is_some()
                && libr9::close(out_w)
                && libr9::close(in_w)
                && libr9::close(out_r);
            if !ready {
                libr9::exits("the child did not get ready to exec");
            }
            libr9::exec("/boot/bin/wc", &[]);
            libr9::exits("the exec failed")
        }
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("init: the fork for wc failed"),
    }
    if !libr9::close(in_r) || !libr9::close(out_w) {
        libr9::exits("init: the close of a pipe of wc failed");
    }
    if !libr9::write_all(in_w, data) || !libr9::close(in_w) {
        libr9::exits("init: the stdin of wc failed");
    }
    let mut len = 0;
    loop {
        if len == buf.len() {
            libr9::exits("init: wc printed too much");
        }
        match libr9::read(out_r, &mut buf[len..]) {
            Some(0) => break,
            Some(n) => len += n,
            None => libr9::exits("init: the read of the stdout pipe of wc failed"),
        }
    }
    if !libr9::close(out_r) {
        libr9::exits("init: the close of the stdout pipe of wc failed");
    }
    let mut msg = [0u8; AWAIT_BUF_LEN];
    if !libr9::await_child(&mut msg).is_some_and(|msg| exited_with(msg, want)) {
        libr9::exits("init: wc did not exit as it should");
    }
    core::str::from_utf8(&buf[..len]).unwrap_or("not text")
}
