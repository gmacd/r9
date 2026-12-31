//! The checks of the commands of the `tools` crate, which is tested on the host: what they do with
//! files, descriptors and errors.

use super::tools::{ends_with, now, pipe, start};
use super::*;
use crate::harness::Ran;

/// Run every check.
pub fn check() {
    check_tail();
    check_du();
    check_dumps();
    check_dd();
    check_pairs();
    check_chmod();
    check_diff();
    check_awk();
    check_many_arguments();
    check_man();
    check_history();
    check_tar();
    check_bc_fmt_file();
    check_ns();
}

/// Expect the program `name`, run on `args` and `input`, to print `output` and nothing else.
#[track_caller]
fn makes(name: &str, args: &[&str], input: &[u8], output: &str) {
    capture(&format!("/boot/bin/{name}"), args, input).expect_ok(output);
}

/// A program gets every argument of thousands, also from the shell.  One more than fit is an error
/// that the program at fault says.
fn check_many_arguments() {
    let names: Vec<String> =
        (0..10_000).map(|n| format!("a_name_of_thirty_bytes_{n:07}")).collect();
    let mut args: Vec<&str> = names.iter().map(String::as_str).collect();
    prints("echo", &args, &(args.join(" ") + "\n"));
    args.clear();
    args.resize(32_766, "");
    let ran = capture("/boot/bin/echo", &args, b"");
    expect(ran.status.is_empty() && ran.output.len() == args.len(), "echo of the most arguments");
    args.push("");
    let ran = capture("/boot/bin/echo", &args, b"");
    expect(ran.status == "too many arguments" && ran.output.is_empty(), "one argument too many");

    enter("/tmp/many");
    for n in 0..200 {
        make_file(&format!("file{n}"), b"a word\n", 0o644);
    }
    let run = |line: &str, output: &str| {
        capture("/boot/bin/rc", &["-c", line], b"").expect_ok(output);
    };
    run("/boot/bin/cat * | /boot/bin/wc -l", "    200 \n");
    run("/boot/bin/rm *; /boot/bin/ls", "");
    leave("/tmp/many");
    libr9::println!("many arguments: ok");
}

/// `tail` of short and long files, of a pipe and of the rest of a file, and with `-f`; and `tr`.
fn check_tail() {
    enter("/tmp/tail");
    let line = |n: usize| format!("{n:07}\n");
    let many: String = (0..30_000).map(line).collect();
    make_file("many", many.as_bytes(), 0o644);
    make_file("few", b"a\nb\nc", 0o644);
    prints("tail", &["many"], &many[many.len() - 80..]);
    prints("tail", &["-9000", "many"], &many[many.len() - 72_000..]);
    prints("tail", &["-c", "5", "many"], "9999\n");
    prints("tail", &["+29999", "many"], &many[many.len() - 16..]);
    prints("tail", &["-2r", "many"], &(line(29_999) + &line(29_998)));
    prints("tail", &["-r", "few"], "c\nb\na\n");
    makes("tail", &["-1"], b"x\ny\n", "y\n");
    makes("tail", &["-1f"], b"x\ny\n", "y\n");
    expect(capture("/boot/bin/tail", &["-r", "many"], b"").output.len() == many.len(), "tail -r");
    fails("tail", &["none"], &[("none", NOT_FOUND)]);
    misused("tail", "[+-number[lbc][rf]] [-fr] [-n lines] [-c bytes] [file]", &[&["-x"]]);

    let few = File::open("few", libr9::OREAD).unwrap_or_else(|err| libr9::fail("few", err));
    expect(few.seek(2, libr9::SEEK_SET) == Ok(2), "a seek failed");
    let (out, theirs) = pipe();
    let rest = start("tail", &["-9"], [Some(&few), Some(&theirs)], &[&out]);
    drop(theirs);
    ends_with(rest, "");
    expect(takes(&out, b"b\nc"), "tail did not start where its input was");

    let (out, theirs) = pipe();
    let follower = start("tail", &["-1f", "few"], [None, Some(&theirs)], &[&out]);
    drop(theirs);
    expect(takes(&out, b"c"), "tail -f did not print the end");
    let more = File::append("few", 0o644).and_then(|file| file.write(b"d\n"));
    more.unwrap_or_else(|err| libr9::fail("few", err));
    expect(takes(&out, b"d\n"), "tail -f did not print what was added");
    make_file("few", b"e", 0o644);
    expect(takes(&out, b"e"), "tail -f did not start again");
    let killed = File::open(&format!("/proc/{follower}/ctl"), libr9::OWRITE);
    let killed = killed.and_then(|file| file.write(b"kill"));
    killed.unwrap_or_else(|err| libr9::fail("kill", err));
    ends_with(follower, "killed");

    makes("tr", &["a-c", "A-C"], "abcdé\u{ff}".as_bytes(), "ABCdé\u{ff}");
    makes("tr", &["-cs", "a-z", "\n"], b"two, words", "two\nwords");
    misused("tr", "[-cds] [string1 [string2]]", &[&[], &["a"]]);
    leave("/tmp/tail");
    libr9::println!("tail and tr: ok");
}

/// Whether the next that `file` gives is `text`.
fn takes(file: &File, text: &[u8]) -> bool {
    let mut got = [0; 16];
    let mut len = 0;
    while len < text.len() {
        match file.read(&mut got[len..text.len()]) {
            Ok(0) | Err(_) => return false,
            Ok(more) => len += more,
        }
    }
    got[..len] == *text
}

/// `du` of files, of directories, of one that is bound into itself, and of none.
fn check_du() {
    enter("/tmp/du");
    make_dir("d");
    make_dir("d/e");
    make_file("d/a", &[0; 1025], 0o644);
    make_file("d/e/b", b"b", 0o644);
    set_time("d/a", 77);
    prints("du", &[], "1\t./d/e\n3\t./d\n3\t.\n");
    prints("du", &["d", "d/a"], "1\td/e\n3\td\n2\td/a\n");
    prints("du", &["-s", "d/"], "3\td/\n");
    prints("du", &["-s", "d", "d/e", "d"], "3\td\n1\td/e\n3\td\n");
    prints("du", &["-n", "d/e"], "1\td/e/b\n1\td/e\n");
    prints("du", &["-t", "d/a"], "77\td/a\n");
    let all = capture("/boot/bin/du", &["-a", "d"], b"").output;
    let has = |line| all.lines().any(|other| other == line);
    expect(has("2\td/a") && has("1\td/e/b") && all.lines().count() == 4, "du -a left a file out");
    let bound = libr9::path_bind("/tmp/du", "/tmp/du/d/e", libr9::MAFTER);
    bound.unwrap_or_else(|err| libr9::fail("bind", err));
    let looped = capture("/boot/bin/du", &["-s", "/tmp/du"], b"");
    expect(looped.status.is_empty() && looped.errors.is_empty(), "du did not end in a loop");
    unbind("/tmp/du/d/e");
    fails("du", &["none"], &[("none", NOT_FOUND)]);
    capture("/boot/bin/du", &["-f", "none", "d/e/b"], b"").expect_error(
        "1\td/e/b\n",
        "",
        NOT_FOUND,
    );
    misused("du", "[-aefhnqstu] [-b size] [-p prefix] [file ...]", &[&["-z"], &["-b", "x"]]);
    leave("/tmp/du");
    libr9::println!("du: ok");
}

/// `xd`, `strings` and `sum` of one file and of several.
fn check_dumps() {
    enter("/tmp/xd");
    make_file("a", b"one two three\n\0\0\0", 0o644);
    make_file("b", b"", 0o644);
    let a = "0000000  6f6e6520 74776f20 74687265 650a0000\n0000010  00000000\n0000011\n";
    prints("xd", &["a"], a);
    prints("xd", &["b", "a"], &format!("b\n0000000\na\n{a}"));
    makes("xd", &["-u", "-c"], b"\n", "0000000  \\n\n0000001\n");
    prints("strings", &["a"], "       0: one two three\n");
    prints("strings", &["-m", "14", "a", "b"], "a:\nb:\n");
    makes("strings", &["-m1"], b"\0x", "       1: x\n");
    prints("sum", &["-r", "a", "b"], "02509     1 a\n00000     0 b\n");
    makes("sum", &["-5"], b"abc", "00294     1\n");
    let missing = [("none", NOT_FOUND)];
    for name in ["xd", "strings", "sum"] {
        fails(name, &["none"], &missing);
    }
    misused("strings", "[-m min] [file ...]", &[&["-m", "0"], &["-x"]]);
    misused("sum", "[-5r] [file ...]", &[&["-x"]]);
    leave("/tmp/xd");
    libr9::println!("xd, strings and sum: ok");
}

/// `dd` with a block that takes several reads, into the middle of a file, and with its counts.
fn check_dd() {
    enter("/tmp/dd");
    let data: Vec<u8> = (0..50_000u32).map(|n| (n % 251) as u8).collect();
    make_file("a", &data, 0o644);
    let dd = |line: &str, input: &[u8]| {
        let args: Vec<&str> = line.split_ascii_whitespace().collect();
        capture("/boot/bin/dd", &args, input)
    };
    dd("-if a -of b -bs 20k", b"").expect_error("", "2+1 records in\n2+1 records out\n", "");
    expect(read_file("b") == data, "dd changed the data");
    dd("-if a -of b -bs 10 -iseek 5 -skip 1 -oseek 2 -count 3 -trunc 0 -quiet 1", b"")
        .expect_ok("");
    let mut changed = data.clone();
    changed[20..50].copy_from_slice(&data[60..90]);
    expect(read_file("b") == changed, "dd copied to or from the wrong place");
    dd("-if a -of b -bs 1k -count 1 -quiet 1", b"").expect_ok("");
    expect(read_file("b") == data[..1024], "dd did not empty the file");
    dd("-conv ucase", b"abc").expect_error("ABC", "0+1 records in\n0+1 records out\n", "");
    let cut = "0+1 records in\n1+0 records out\n1 truncated records\n";
    dd("-obs 4 -cbs 4 -conv block", b"abcde\n").expect_error("abcd", cut, "");
    let no_seek = "a pipe has no places to seek to";
    let refused = format!("dd: stdin: {no_seek}\n0+0 records in\n0+0 records out\n");
    dd("-iseekb 2", b"abc").expect_error("", &refused, no_seek);
    let ((ours, input), (out, output)) = (pipe(), pipe());
    let args = ["-bs", "100", "-count", "2", "-quiet", "1"];
    let copy = start("dd", &args, [Some(&input), Some(&output)], &[&ours, &out]);
    drop((input, output));
    for part in [b"ab", b"cd"] {
        ours.write(part).unwrap_or_else(|err| libr9::fail("pipe", err));
        expect(takes(&out, part), "dd did not copy what a pipe gave");
    }
    ends_with(copy, "");
    dd("-if none", b"").expect_error("", "dd: none: file does not exist\n", NOT_FOUND);
    dd("-conv ibm", b"").expect_error("", "dd: ibm: no EBCDIC here\n", "no EBCDIC here");
    leave("/tmp/dd");
    libr9::println!("dd: ok");
}

/// `comm` and `join` of a file and standard input, and the files that `split` makes.
fn check_pairs() {
    enter("/tmp/pairs");
    make_file("a", b"a 1\nb 2\nd 3\n", 0o644);
    makes("comm", &["a", "-"], b"a 1\nc 2\n", "\t\ta 1\nb 2\n\tc 2\nd 3\n");
    makes("comm", &["-3", "-", "a"], b"a 1\nb 2\n", "\td 3\n");
    makes("join", &["-a", "1", "a", "-"], b"b x\nc y\nd z\n", "a 1\nb 2 x\nd 3 z\n");
    for name in ["comm", "join"] {
        fails(name, &["a", "none"], &[("none", NOT_FOUND)]);
    }
    misused("comm", "[-123] file1 file2", &[&["a"], &["-4", "a", "a"], &["a", "a", "a"]]);

    works("split", &["-n", "2", "a"]);
    expect_file("xaa", b"a 1\nb 2\n", 0o666);
    expect_file("xab", b"d 3\n", 0o666);
    expect(is_gone("xac"), "split made a file too many");
    makes("split", &["-n1", "-f", "y"], b"1\n2", "");
    expect(read_file("yaa") == b"1\n" && read_file("yab") == b"2", "split changed the end");
    let parts = b"top\n#one 1\nx\n#two 2\ny";
    makes("split", &["-e", "^#([a-z]*)", "-s", ".c", "-x", "-f", "z"], parts, "");
    expect(read_file("zaa") == b"top\n", "split lost what is before the first match");
    expect(read_file("one.c") == b"x\n" && read_file("two.c") == b"y\n", "split by a match");
    let rest = capture("/boot/bin/split", &["-n1", "-f", "w"], &b"\n".repeat(678));
    rest.expect_error("", "split: the last piece: has all the rest\n", "has all the rest");
    expect(read_file("wzz") == b"\n\n\n", "split lost the rest");
    let many = b"\n".repeat(678);
    let rest = capture("/boot/bin/split", &["-x", "-e", "^$", "-f", "v"], &many);
    expect(
        rest.status == "has all the rest" && read_file("vzz").is_empty(),
        "split -x wrote a line",
    );
    fails("split", &["-e", "("], &[("(", "unmatched (")]);
    leave("/tmp/pairs");
    libr9::println!("comm, join and split: ok");
}

/// `chmod` of files and of a directory, `time` of commands that end in several ways, and `cal`.
fn check_chmod() {
    enter("/tmp/chmod");
    make_file("a", b"", 0o644);
    make_file("b", b"", 0o600);
    make_dir("d");
    let modes = || ["a", "b", "d"].map(|name| path_stat(name).map_or(0, |stat| stat.mode));
    works("chmod", &["go+w", "a", "b", "d"]);
    expect(modes() == [0o666, 0o622, libr9::DMDIR | 0o777], "chmod go+w did something else");
    works("chmod", &["750", "a", "d"]);
    expect(modes() == [0o750, 0o622, libr9::DMDIR | 0o750], "chmod 750 did something else");
    fails("chmod", &["-x", "none", "a"], &[("none", NOT_FOUND)]);
    expect(modes()[0] == 0o640, "chmod stopped at a file that is not there");
    let wrong: [&[&str]; 4] = [&[], &["644"], &["888", "a"], &["+q", "a"]];
    misused("chmod", "[0777 | [ugoa][+-=][rwxalt]] file ...", &wrong);

    let time = |args: &[&str]| {
        let ran = capture("/boot/bin/time", args, b"in");
        let line = ran.errors.lines().last().unwrap_or("").split_once(" \t ");
        let (times, line) = line.unwrap_or_else(|| libr9::exits("selftest: time printed no time"));
        expect(times.split(' ').count() == 3, "time printed something else than three times");
        for (time, unit) in times.split(' ').zip(["u", "s", "r"]) {
            let parts = time.strip_suffix(unit).and_then(|time| time.split_once('.'));
            let is_time = parts.is_some_and(|(whole, part)| {
                whole.parse::<u64>().is_ok() && part.len() == 2 && part.parse::<u8>().is_ok()
            });
            expect(is_time, "time printed something else");
        }
        (ran.output, String::from(line), ran.status)
    };
    let done = |output: &str, line: &str, status: &str| (output.into(), line.into(), status.into());
    expect(time(&["/boot/bin/cat"]) == done("in", "/boot/bin/cat", ""), "time of cat");
    let many = ["/boot/bin/echo", "1", "2", "3", "4", "5"];
    expect(time(&many) == done("1 2 3 4 5\n", "/boot/bin/echo 1 2 3 4 ...", ""), "time of echo");
    let failed = done("", "/boot/bin/test # status=false", "false");
    expect(time(&["/boot/bin/test"]) == failed, "time of a command that fails");
    let missing = done("", "none # status=file does not exist", NOT_FOUND);
    expect(time(&["none"]) == missing, "time of no command");
    let line = "/boot/bin/test & exec /boot/bin/time /boot/bin/sleep 1";
    let ran = capture("/boot/bin/rc", &["-c", line], b"");
    let is_right = ran.errors.ends_with(" /boot/bin/sleep 1\n") && ran.status.is_empty();
    expect(is_right, "time took another child for its command");
    let real = ran.errors.split(' ').nth(2).and_then(|real| real.split_once('.'));
    let is_long = real.is_some_and(|(whole, _)| whole.parse::<u64>().is_ok_and(|whole| whole >= 1));
    expect(is_long, "a sleep of a second took less");
    misused("time", "command [arg ...]", &[&[]]);

    let sep =
        " S  M Tu  W Th  F  S\n       1  2 14 15 16\n17 18 19 20 21 22 23\n24 25 26 27 28 29 30\n";
    prints("cal", &["sep", "1752"], &format!("   Sep 1752\n{sep}"));
    let year = Date::from_seconds(now().cast_signed()).year;
    let this = capture("/boot/bin/cal", &[], b"").output;
    expect(this.lines().next().is_some_and(|line| line.ends_with(&format!(" {year}"))), "cal");
    misused("cal", "[-s 1..7] [month] [year]", &[&["0"], &["1", "2", "3"]]);
    leave("/tmp/chmod");
    libr9::println!("chmod, time and cal: ok");
}

/// `diff` of files, of standard input and of directories, its status, and a script that `ed` does.
fn check_diff() {
    enter("/tmp/diff");
    make_dir("a");
    make_dir("b");
    let (old, new) = (b"1\n2\n3\n4\n", b"0\n1\n2\nx\n");
    make_file("a/f", old, 0o644);
    make_file("b/f", new, 0o644);
    let gives = |args: &[&str], input: &[u8], output: &str, status: &str| {
        let ran = capture("/boot/bin/diff", args, input);
        if (ran.output.as_str(), ran.status.as_str()) != (output, status) {
            libr9::println!("diff {args:?}: {:?} {:?} {:?}", ran.output, ran.errors, ran.status);
            libr9::exits("selftest: diff did something else");
        }
    };
    let plain = "0a1\n> 0\n3,4c4\n< 3\n< 4\n---\n> x\n";
    gives(&["a/f", "b/f"], b"", plain, "some");
    gives(&["a/f", "b"], b"", plain, "some");
    gives(&["a", "b/f"], b"", plain, "some");
    gives(&["-", "b/f"], old, plain, "some");
    gives(&["-", "a/f"], old, "", "");
    gives(&["-", "-"], old, "", "");
    gives(&["a/f", "a/f", "-"], old, "", "");
    gives(&["a/f", "b/"], b"", plain, "some");
    gives(&["-m", "a/f", "b/f"], b"", &format!("diff a/f b/f\n{plain}"), "some");
    let script = capture("/boot/bin/diff", &["-e", "a/f", "b/f"], b"").output;
    works("cp", &["a/f", "copy"]);
    capture("/boot/bin/ed", &["-", "copy"], format!("{script}w\nq\n").as_bytes());
    expect_file("copy", new, 0o644);

    make_file("a/bin", b"\0a", 0o644);
    make_file("b/bin", b"\0b", 0o644);
    make_file("a/one", b"", 0o644);
    make_file("b/two", b"", 0o644);
    make_dir("a/mixed");
    make_file("b/mixed", b"", 0o644);
    for dir in ["a/sub", "b/sub"] {
        make_dir(dir);
        make_file(&format!("{dir}/g"), dir.as_bytes(), 0o644);
    }
    let start = "binary files a/bin b/bin differ\n";
    let mixed = "a/mixed is a directory and b/mixed is not\n";
    let sub = "diff a/sub/g b/sub/g\n1c1\n< a/sub\n---\n> b/sub\n";
    let (one, two) = ("Only in a: one\n", "Only in b: two\n");
    let common = "Common subdirectories: a/sub and b/sub\n";
    let files = format!("{start}diff a/f b/f\n{plain}{mixed}{one}");
    gives(&["a", "b"], b"", &format!("{files}{common}{two}"), "some");
    let script = capture("/boot/bin/diff", &["-e", "a", "b"], b"").output;
    expect(!script.contains("Only in"), "diff -e said what is in one directory only");
    gives(&["-r", "a", "b"], b"", &format!("{files}{sub}{two}"), "some");
    gives(
        &["a", "a"],
        b"",
        "Common subdirectories: a/mixed and a/mixed\nCommon subdirectories: a/sub and a/sub\n",
        "",
    );
    gives(&["none", "a/f", "b/f"], b"", &format!("diff a/f b/f\n{plain}"), "error");
    misused("diff", "[-abcefmnruw] file1 ... file2", &[&[], &["a"], &["-q", "a", "b"]]);
    leave("/tmp/diff");
    libr9::println!("diff: ok");
}

/// `awk` with operands and options, its mathematics, its own files, commands in both directions, and
/// what it says when something is wrong.
fn check_awk() {
    enter("/tmp/awk");
    make_file("few", b"a 1\nb 2\nc 3\n", 0o644);
    make_file("sum", b"{ n += $2 }\n", 0o644);
    make_file("last", b"END { print n, x\n print 1 / y }\n", 0o644);
    makes("awk", &["$2 > 1 { print NR, $1 }", "few"], b"", "2 b\n3 c\n");
    makes("awk", &["-F:", "-v", "x=\\t", "{ print x $2 }"], b"a:b\n", "\tb\n");
    makes("awk", &["-Ft", "{ print $2 }", "-", "few"], b"a b\tc\n", "c\n\n\n\n");
    makes("awk", &["-f", "sum", "-f", "last", "few", "x=end", "y=2"], b"", "6 end\n0.5\n");
    let numbers = "BEGIN { printf \"%.4f %.4f %.4f %.4f %.4f %.4f %g\", sin(1), cos(1), exp(1), \
                   log(2), sqrt(2), atan2(1, 2), 2 ^ 0.5 }";
    makes("awk", &[numbers], b"", "0.8415 0.5403 2.7183 0.6931 1.4142 0.4636 1.41421");
    let copy =
        "{ print > \"copy\" } END { close(\"copy\"); print \"d\" >> \"copy\"; close(\"copy\")
                while ((getline line < \"copy\") > 0) n++; print n }";
    makes("awk", &[copy, "few"], b"", "4\n");
    expect_file("copy", b"a 1\nb 2\nc 3\nd\n", 0o666);

    let faults = |args: &[&str], output: &str, errors: &str, status: &str| {
        let ran = capture("/boot/bin/awk", args, b"");
        if (&ran.output[..], &ran.errors[..], &ran.status[..]) != (output, errors, status) {
            libr9::println!("awk {args:?}: {:?} {:?} {:?}", ran.output, ran.errors, ran.status);
            libr9::exits("selftest: awk did something else");
        }
    };
    faults(&["-f", "sum", "-f", "last", "few"], "6 \n", "awk: last:2: division by zero\n", "error");
    faults(&["{ print", "few"], "", "awk: 1: syntax error at the end of the program\n", "error");
    faults(&["{ print }", "none"], "", &format!("awk: none: {NOT_FOUND}\n"), "error");
    faults(
        &["-safe", "{ print > $1 }"],
        "",
        "awk: 1: commands and files aren't allowed\n",
        "error",
    );
    faults(&["BEGIN { exit 3 }"], "", "", "3");
    let synopsis = "[-F fs] [-safe] [-v var=value] [-f progfile | prog] [file ...]";
    misused("awk", synopsis, &[&[], &["-x"], &["-f"], &["-v", "x", "1"]]);

    let script = "rfork ne; /boot/bin/bind /boot/bin /bin; x=here; awk '
        BEGIN {
            print \"b\" | \"sort\"; print \"first\" | \"cat\"; print \"a\" | \"sort\"
            print close(\"cat\") close(\"sort\")
            while ((\"echo 1; echo 2\" | getline n) > 0) sum += n
            print sum, system(\"echo in rc; exit 4\"), system(\"exit no\"), ENVIRON[\"x\"]
            print \"last\" | \"cat\"
        }'";
    let expected = "first\na\nb\n00\nin rc\n3 4 1 here\nlast\n";
    capture("/boot/bin/rc", &["-c", script], b"").expect_ok(expected);
    leave("/tmp/awk");
    libr9::println!("awk: ok");
}

/// `man` of a page in a file, of pages by their names and by a name in them, and of none.
fn check_man() {
    enter("/tmp/man");
    let page = b".TH PAGE 1\n.SH NAME\npage \\- one page\n.SH FILES\n.TP\n.B x\nhas\n.BR y (2)\n";
    make_file("page", page, 0o644);
    let head = format!("PAGE(1){0}r9{0}PAGE(1)\n", " ".repeat(27));
    let set = format!("{head}\nNAME\n     page - one page\n\nFILES\n     x    has y(2)\n");
    prints("man", &["./page"], &set);
    prints("man", &["./page", "./page"], &set);
    prints("man", &["./page", "../man/page"], &format!("{set}\n{set}"));
    misused("man", "[-Snw] [section ...] title ...", &[&[], &["-x"]]);

    let manual = |command: &str| {
        let script = format!("rfork n; /boot/bin/bind /boot/lib /lib; /boot/bin/man {command}");
        capture("/boot/bin/rc", &["-c", &script], b"")
    };
    manual("-w LS unmount 1 intro").expect_error(
        "/lib/man/1/ls\n/lib/man/1/bind\n/lib/man/1/0intro\n",
        "man: 1: no manual page\n",
        "no man",
    );
    manual("-w cp MV 1").expect_error("/lib/man/1/cp\n", "man: 1: no manual page\n", "no man");
    fails("man", &["./none"], &[("./none", NOT_FOUND)]);
    fails("man", &["../man"], &[("../man", IS_DIR)]);
    fails("man", &["-w", "../man"], &[("../man", IS_DIR)]);
    manual("-w 1 4 man ramfs").expect_ok("/lib/man/1/man\n/lib/man/4/ramfs\n");
    manual("-Sw unmount").expect_error("", "man: unmount: no manual page\n", "no man");
    expect(manual("cat").output.starts_with("CAT(1) "), "man printed another page");
    leave("/tmp/man");
    libr9::println!("man: ok");
}

/// A shell that keeps what it reads, and `"`, which finds that again.
fn check_history() {
    enter("/tmp/history");
    let shell = |arguments: &str, input: &[u8]| {
        let script = format!(
            "rfork ne; /boot/bin/bind /boot/bin /bin; bind -a /boot/rc/bin /bin
             history=/tmp/history/kept; {arguments}"
        );
        capture("/boot/bin/rc", &["-c", &script], input)
    };
    let typed = b"echo a\n\nfor(i in b){\n\techo $i\n}\n\"\necho a\necho c\n";
    let ran = shell("rc -i", typed);
    expect(
        ran.output == "a\nb\nfor(i in b){\n\techo $i\n}\na\nc\n",
        "the shell did something else",
    );
    let kept = b"echo a\nfor(i in b){\x01\techo $i\x01}\n\"\necho a\necho c\n";
    expect_file("kept", kept, libr9::DMAPPEND | 0o600);
    shell("'\"'", b"").expect_ok("echo c\n");
    shell("'\"' ec", b"").expect_ok("echo a\necho c\n");
    shell("'\"' -1 for", b"").expect_ok("for(i in b){\n\techo $i\n}\n");
    shell("'\"' x", b"").expect_ok("");
    shell("history=(); '\"' x", b"").expect_error("", "\": there is no $history\n", "no history");
    shell("history=''; '\"' x", b"").expect_error("", "\": there is no $history\n", "no history");
    leave("/tmp/history");
    libr9::println!("history: ok");
}

/// `tar` writes a tree and makes it again, adds to an archive, and makes nothing outside the
/// directory, and `dircp` copies a tree with its times.
fn check_tar() {
    enter("/tmp/tar");
    let tar = |args: &[&str]| capture("/boot/bin/tar", args, b"");
    let mtime = |path: &str| path_stat(path).map_or(0, |stat| stat.mtime);
    let long = format!("{}/{}", "d".repeat(60), "e".repeat(60));
    shell(&format!("mkdir from from/empty from/{0}; echo one >from/a", "d".repeat(60)))
        .expect_ok("");
    make_file(&format!("from/{long}"), &[b'x'; 20_000], 0o600);
    set_time("from/a", 77);
    set_time("from/empty", 78);

    tar(&["cf", "a.tar", "from"]).expect_ok("");
    let names = format!("from/\nfrom/a\nfrom/{0}/\nfrom/{long}\nfrom/empty/\n", "d".repeat(60));
    tar(&["tf", "a.tar"]).expect_ok(&names);
    tar(&["tvf", "a.tar", "from/a"]).expect_ok("--rw-rw-rw-        4 Jan  1 00:01 1970 from/a\n");
    tar(&["rf", "a.tar", "from/a"]).expect_ok("");
    tar(&["tf", "a.tar"]).expect_ok(&format!("{names}from/a\n"));
    tar(&["tf", "a.tar", "from/a", "none"]).expect_error(
        "from/a\nfrom/a\n",
        "tar: none: not in the archive\n",
        "not in the archive",
    );

    shell("mkdir to; cd to; tar xf ../a.tar; echo two >from/a; tar xkf ../a.tar; cat from/a")
        .expect_ok("two\n");
    shell("cd to; tar xTf ../a.tar from/a; cat from/a").expect_ok("one\n");
    expect(mtime("to/from/a") == 77, "tar set another time");
    expect_file(&format!("to/from/{long}"), &[b'x'; 20_000], 0o600);

    shell("cd to; tar cf ../up.tar ../from/a >[2]/dev/null; mkdir in; cd in; tar xf ../../up.tar")
        .expect_error(
            "",
            "tar: ../from/a: leads out of the directory, and is left out\n",
            "leads out of the directory, and is left out",
        );
    shell("tar cf from/self.tar from; tar tf from/self.tar from/self.tar")
        .expect_error(
            "",
            "tar: from/self.tar: is the archive, and is left out\ntar: from/self.tar: not in the archive\n",
            "not in the archive",
        );
    shell("rm from/self.tar; mkdir copy; dircp from copy").expect_ok("");
    expect(mtime("copy/a") == 77 && mtime("copy/empty") == 78, "dircp set another time");
    expect_file(&format!("copy/{long}"), &[b'x'; 20_000], 0o600);

    let own = "is the archive, and is left alone";
    let error = format!("tar: own/s.tar: {own}\n");
    shell(
        "mkdir own; echo first >own/s.tar; tar cf s.tar own; mv s.tar own/s.tar; tar xf own/s.tar",
    )
    .expect_error("", &error, own);
    shell("tar x <own/s.tar").expect_error("", &error, own);
    tar(&["tf", "own/s.tar"]).expect_ok("own/\nown/s.tar\n");

    shell("mkdir late late/d; echo f >late/d/f; cd late; tar cf ../l.tar d/f").expect_ok("");
    set_time("late/d", 79);
    shell("cd late; chmod 750 d; tar rf ../l.tar d; mkdir ../l; cd ../l; tar xTf ../l.tar")
        .expect_ok("");
    expect(path_stat("l/d").is_ok_and(|stat| stat.mode & 0o777 == 0o750), "another mode");
    expect(mtime("l/d") == 79, "a directory that came late has another time");
    shell("chmod 700 late/d; cd late; tar rf ../l.tar d; mkdir ../m; cd ../m; tar xTRf ../l.tar")
        .expect_ok("");
    expect(path_stat("m/d").is_ok_and(|stat| stat.mode & 0o777 == 0o700), "not the last mode");
    make_file("empty", b"", 0o644);
    fails("tar", &["tf", "empty"], &[("empty", "is empty")]);

    make_file("bad", &[b'x'; 1024], 0o644);
    fails("tar", &["tf", "bad"], &[("bad", "bad checksum in a header")]);
    shell("{cat bad; cat a.tar} >damaged; tar tsf damaged from/empty").expect_error(
        "from/empty/\n",
        "tar: archive: is damaged, and a part was passed over\n",
        "is damaged, and a part was passed over",
    );
    fails("tar", &["tf", "none"], &[("none", NOT_FOUND)]);
    fails("tar", &["cf", "x.tar", "none"], &[("none", NOT_FOUND)]);
    fails("tar", &["xf", "x.tgz"], &[("x.tgz", "there is no program for compressed archives")]);
    misused("tar", "[crtx][PRTfgikmpsuvz] [archive] [file ...]", &[&[], &["q"], &["xf"], &["cx"]]);
    leave("/tmp/tar");
    libr9::println!("tar and dircp: ok");
}

/// What `script` does in a shell that has the programs of the boot archive only.
fn shell(script: &str) -> Ran {
    let script =
        format!("rfork ne; /boot/bin/bind /boot/bin /bin; bind -a /boot/rc/bin /bin; {script}");
    capture("/boot/bin/rc", &["-c", &script], b"")
}

/// `bc` calculates from files and from standard input, `fmt` fills lines, and `file` knows what is in the
/// files of the archive, without reading from devices.
fn check_bc_fmt_file() {
    enter("/tmp/bc");
    makes(
        "bc",
        &[],
        b"scale=20; 1/3; 2^100",
        ".33333333333333333333\n1267650600228229401496703205376\n",
    );
    makes(
        "bc",
        &["-l"],
        b"s(1); scale=5; e(1)",
        ".84147098480789650665250232163029899962256306079837\n2.71828\n",
    );
    make_file("fact", b"define f(n) {\nif (n < 2) return 1\nreturn n * f(n - 1)\n}\n5\n", 0o644);
    makes("bc", &["-s", "fact"], b"print f(20); 7", "2432902008176640000\n");
    make_file("ends", b"\"end\n\"; quit\n", 0o644);
    makes("bc", &["ends"], b"5", "end\n");
    capture("/boot/bin/bc", &["fact"], b"f(3)\n1/0; 8\n9\n").expect_error(
        "5\n6\n9\n",
        "bc: stdin:2: division by zero\n",
        "error",
    );
    fails("bc", &["none"], &[("none", NOT_FOUND)]);
    misused("bc", "[-l] [-s] [file ...]", &[&["-c"]]);

    makes("fmt", &["-l", "10"], b"aa bb cc dd\n\n  ee\n", "aa bb cc\ndd\n\n  ee\n");
    make_file("text", b"One.\nTwo\n", 0o644);
    makes("fmt", &["-ji9", "text", "text"], b"", "\t One.\n\t Two\n\n\t One.\n\t Two\n");
    shell("tabstop=4 fmt -i4 text").expect_ok("\tOne.  Two\n");
    capture("/boot/bin/fmt", &["none", "text"], b"").expect_error(
        "One.  Two\n",
        &format!("fmt: none: {NOT_FOUND}\n"),
        NOT_FOUND,
    );
    misused("fmt", "[-j] [-l n] [-w n] [-i n] [file ...]", &[&["-l"], &["-l0"], &["-ix"], &["-q"]]);

    make_file("empty", b"", 0o644);
    shell("tar cf a.tar text; file a.tar empty text /tmp /dev/null /dev/consctl /boot/rc/bin/dircp")
        .expect_ok(
            "a.tar:              tar archive\nempty:              empty\ntext:               ASCII text\n/tmp:               directory\n/dev/null:          device\n/dev/consctl:       device\n/boot/rc/bin/dircp: rc script\n",
    );
    makes("file", &["-m", "text"], b"", "text: text/plain\n");
    shell("cat text | file; file </dev/cons; echo x | file -m")
        .expect_ok("stdin: ASCII text\nstdin: device\ntext/plain\n");
    let own = capture("/boot/bin/file", &["/boot/bin/file"], b"");
    expect(own.output.starts_with("/boot/bin/file: ELF program, 64 bits, "), "is no program");
    fails("file", &["none"], &[("none", NOT_FOUND)]);
    misused("file", "[-m] [file ...]", &[&["-x"]]);
    leave("/tmp/bc");
    libr9::println!("bc, fmt and file: ok");
}

/// `ns` prints a script that makes the name space again, that of any process, and an error for
/// none.  A process whose name space changes all the time, and that then ends, is read meanwhile.
fn check_ns() {
    let line = "path=/boot/bin; rfork n; unmount /tmp \\
        bind -bc '#s' /bin; bind -a /boot/lib /bin; bind -c /boot/lib /mnt; bind -a '#e' /mnt; bind /mnt /fd \\
        cd /boot/lib; ns >/env/space; ns $pid >/env/other \\
        rfork N; path=(/boot/bin /bin); . /env/space; ns >/env/again; cmp /env/space /env/again && cmp /env/space /env/other \\
        cat /env/again; rm /env/space /env/again /env/other"
        .replace("\\\n", "\n");
    let ran = capture("/boot/bin/rc", &["-c", &line], b"");
    let is_right = ran.errors.is_empty()
        && ran.output.starts_with("bind '#c' /dev\n")
        && ran.output.contains(
            "\nbind -bc '#s' /bin\nbind -a /boot/lib /bin\n\
             bind -c /boot/lib /mnt\nbind -a '#e' /mnt\nbind /mnt /fd\ncd /boot/lib\n",
        );
    if !is_right {
        libr9::eprintln!("{}{}", ran.output, ran.errors);
    }
    expect(is_right, "ns printed another name space");
    fails("ns", &["99999999"], &[("/proc/99999999/ns", "process does not exist")]);
    misused("ns", "[pid]", &[&["-r"], &["x"], &["1", "2"]]);

    for _ in 0..4 {
        let pid = crate::interrupt::child(libr9::RFNAMEG, || {
            loop {
                let is_bound = libr9::path_bind("/boot/lib", "/mnt", libr9::MAFTER).is_ok()
                    && libr9::path_bind("/boot/bin", "/mnt", libr9::MBEFORE).is_ok();
                expect(is_bound, "no bind");
                expect(libr9::path_unmount(None, "/mnt").is_ok(), "no unmount");
            }
        });
        let path = format!("/proc/{pid}/ns");
        for n in 0..400 {
            if n == 300 {
                write_file(&format!("/proc/{pid}/ctl"), b"kill");
            }
            let Ok(text) = libr9::File::open(&path, libr9::OREAD).and_then(|file| {
                let mut buf = [0; 4096];
                file.read(&mut buf).map(|n| buf[..n].to_vec())
            }) else {
                expect(n >= 300, "a name space can't be read");
                break;
            };
            let binds = text.split(|&byte| byte == b'\n').filter(|line| line.ends_with(b" /mnt"));
            expect(binds.count() <= 2, "a name space has too much");
        }
        expect(libr9::wait().is_ok(), "no child to wait for");
    }
    libr9::println!("ns: ok");
}
