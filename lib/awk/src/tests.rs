use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use core::cell::RefCell;
use std::prelude::v1::*;

use crate::value::Value;
use crate::{Error, Function, Program, Runner, System, assignment, status};

/// What there is in the world of a test, and what was done there in order.
#[derive(Default)]
struct World {
    files: BTreeMap<Vec<u8>, Vec<u8>>,
    log: Vec<String>,
}

/// A [`System`] in memory.  The command `say x` writes `x` and a newline, `end x` ends with the
/// status `x`, and one that reads has what it read in the log when it is closed.
#[derive(Clone, Default)]
struct Memory(Rc<RefCell<World>>);

struct Reading {
    /// What is left, of which each read gives at most `piece` bytes.
    bytes: Vec<u8>,
    piece: usize,
    status: f64,
}

struct Writing {
    name: Vec<u8>,
    is_command: bool,
    bytes: Vec<u8>,
}

fn show(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

impl Memory {
    fn log(&self, what: String) {
        self.0.borrow_mut().log.push(what);
    }

    fn status_of(command: &[u8]) -> f64 {
        show(command).strip_prefix("end ").map_or(0.0, status)
    }
}

impl System for Memory {
    type Input = Reading;
    type Output = Writing;

    fn stdin(&mut self) -> Reading {
        let bytes = self.0.borrow().files.get(&b"stdin"[..]).cloned().unwrap_or_default();
        Reading { bytes, piece: 5, status: 0.0 }
    }

    fn open(&mut self, name: &[u8]) -> Result<Reading, String> {
        let bytes = self.0.borrow().files.get(name).cloned().ok_or("does not exist")?;
        Ok(Reading { bytes, piece: 7, status: 0.0 })
    }

    fn create(&mut self, name: &[u8], is_append: bool) -> Result<Writing, String> {
        if name.starts_with(b"/no") {
            return Err("permission denied".into());
        }
        let mut world = self.0.borrow_mut();
        let file = world.files.entry(name.into()).or_default();
        if !is_append {
            file.clear();
        }
        Ok(Writing { name: name.into(), is_command: false, bytes: Vec::new() })
    }

    fn read_from(&mut self, command: &[u8]) -> Result<Reading, String> {
        self.log(format!("start {}", show(command)));
        let said = show(command).strip_prefix("say ").map(|said| format!("{said}\n"));
        let bytes = said.unwrap_or_default().into_bytes();
        Ok(Reading { bytes, piece: 100, status: Memory::status_of(command) })
    }

    fn write_to(&mut self, command: &[u8]) -> Result<Writing, String> {
        self.log(format!("start {}", show(command)));
        Ok(Writing { name: command.into(), is_command: true, bytes: Vec::new() })
    }

    fn read(&mut self, input: &mut Reading, bytes: &mut Vec<u8>) -> Result<bool, String> {
        if input.bytes == b"broken" {
            return Err("i/o error".into());
        }
        let len = input.bytes.len().min(input.piece);
        bytes.extend(input.bytes.drain(..len));
        Ok(len > 0)
    }

    fn write(&mut self, output: &mut Writing, bytes: &[u8]) -> Result<(), String> {
        if output.is_command {
            output.bytes.extend_from_slice(bytes);
        } else {
            if output.name.starts_with(b"/full") {
                return Err("no space".into());
            }
            let mut world = self.0.borrow_mut();
            world.files.entry(output.name.clone()).or_default().extend_from_slice(bytes);
        }
        Ok(())
    }

    fn write_stdout(&mut self, bytes: &[u8]) -> Result<(), String> {
        if self.0.borrow().files.contains_key(&b"/dev/full"[..]) {
            return Err("no space".into());
        }
        self.log(format!("out {}", show(bytes)));
        Ok(())
    }

    fn write_stderr(&mut self, bytes: &[u8]) -> Result<(), String> {
        self.log(format!("err {}", show(bytes)));
        Ok(())
    }

    fn close_input(&mut self, input: Reading) -> f64 {
        input.status
    }

    fn close_output(&mut self, output: Writing) -> f64 {
        if output.is_command {
            self.log(format!("{} read {}", show(&output.name), show(&output.bytes)));
        }
        Memory::status_of(&output.name)
    }

    fn run(&mut self, command: &[u8]) -> Result<f64, String> {
        self.log(format!("run {}", show(command)));
        Ok(Memory::status_of(command))
    }

    fn warn(&mut self, message: &str) {
        self.log(format!("warn {message}"));
    }

    fn time(&mut self) -> f64 {
        1234.0
    }

    fn compute(&mut self, function: Function, x: f64, y: f64) -> f64 {
        match function {
            Function::Atan2 => x.atan2(y),
            Function::Cos => x.cos(),
            Function::Exp => x.exp(),
            Function::Log => x.ln(),
            Function::Power => x.powf(y),
            Function::Sin => x.sin(),
            Function::Sqrt => x.sqrt(),
        }
    }
}

/// Run `program` with the files `files`, whose names are its operands but for `stdin`, and return
/// the log and the result.
fn run_with(
    program: &str,
    operands: &[&str],
    files: &[(&str, &str)],
) -> (Vec<String>, Result<i32, Error>) {
    let memory = Memory::default();
    for (name, bytes) in files {
        memory.0.borrow_mut().files.insert((*name).into(), (*bytes).into());
    }
    let program = match Program::parse(program.as_bytes(), false) {
        Ok(program) => program,
        Err(err) => return (Vec::new(), Err(err)),
    };
    let operands: Vec<&[u8]> =
        core::iter::once(&b"awk"[..]).chain(operands.iter().map(|name| name.as_bytes())).collect();
    let mut runner = Runner::new(&program, memory.clone(), &operands);
    runner.set_environment(b"home", b"/usr/glenda");
    let (_, result) = runner.run();
    let log = core::mem::take(&mut memory.0.borrow_mut().log);
    (log, result)
}

/// What `program` writes to standard output for the input `input`, and then what is wrong.
fn output(program: &str, input: &str) -> String {
    let (log, result) = run_with(program, &[], &[("stdin", input)]);
    let mut out: String = log.iter().filter_map(|line| line.strip_prefix("out ")).collect();
    if let Err(err) = result {
        out += &format!("{err}");
    }
    out
}

/// Each row has a program and what it writes for `input`.
#[track_caller]
fn check(input: &str, rows: &[(&str, &str)]) {
    let mut wrong = String::new();
    for (program, expected) in rows {
        let found = output(program, input);
        if found != *expected {
            wrong += &format!("{program}\n  gives {found:?}\n  not   {expected:?}\n");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// Each row has expressions and what `print` writes for them.
#[track_caller]
fn check_print(rows: &[(&str, &str)]) {
    let programs: Vec<(String, String)> = rows
        .iter()
        .map(|(list, expected)| (format!("BEGIN {{ print {list} }}"), format!("{expected}\n")))
        .collect();
    let rows: Vec<(&str, &str)> = programs.iter().map(|(a, b)| (&a[..], &b[..])).collect();
    check("", &rows);
}

#[test]
fn numbers_and_strings() {
    check_print(&[
        ("1/4, 100000, 1e6, 1e20", "0.25 100000 1000000 100000000000000000000"),
        ("1/3, 1/3 \"\", 1e-7", "0.333333 0.333333 1e-07"),
        ("-0, 3.0, .5, 1., 1e3, 1e+2", "0 3 0.5 1 1000 100"),
        ("\"3x\"+1, \"x\"+1, \"-1e2\"+0, \" 12 \"+0, \"0x1A\"+0", "4 1 -100 12 0"),
        ("+\"3\", -\"3\", !\"3\", !3, !0, !\"\", !\"0\"", "3 -3 0 0 1 1 0"),
        ("1 2, 1 \" \" 2, 1+2 \"x\", 1 -1, 1 \" \" -1", "12 1 2 3x 0 1-1"),
        (r#""a\tb\\c\"\/\101\x41\q""#, "a\tb\\c\"/AAq"),
        (r#""\x3b1 \xe9g", length("\303\251"), length("\303")"#, "α ég 1 1"),
        ("1e15, 1e15 \"\", 123456789012", "1000000000000000 1000000000000000 123456789012"),
        ("0.1+0.2, (1e300 * 1e300 > 1)", "0.3 1"),
    ]);
}

#[test]
fn operators() {
    check_print(&[
        ("2^3^2, -2^2, 2**3, 2^-1, -2^-2", "512 -4 8 0.5 -0.25"),
        ("1-1-1, 2*3%4, 7%-3, -7%3, 5.5%2, 8/2/2", "-1 2 1 -1 1.5 2"),
        ("1+2*3, (1+2)*3, 1 - -1, !x+1", "7 9 2 2"),
        ("1==1.0, 1<2, 2<=1, 2!=2, (2>1), (2>=3)", "1 1 0 0 1 0"),
        ("\"a\"<\"b\", \"10\"<\"9\", 10<9, \"abc\"<1, 2<\"10\"", "1 1 0 0 0"),
        ("1&&0, 1&&2, 0||0, 0||\"a\", \"\"||\"0\"", "0 1 0 1 1"),
        ("1 ? 2 : 3, 0 ? 2 : 0 ? 4 : 5", "2 5"),
        ("(x = 5) x, x += 2, x -= 1, x *= 2, x /= 4, x %= 2, x ^= 3", "55 7 6 12 3 1 1"),
        ("(x = y = 2) x y, 1 + z = 3, z", "222 4 3"),
        ("x++ + ++x, x, x--, --x", "2 2 2 0"),
        ("\"ab\" ~ /b/, \"ab\" ~ \"^b\", \"ab\" !~ /b/, \"a\" \"b\" ~ /ab/", "1 0 0 1"),
        ("!x ~ 1, 1 in y, !(1 in y)", "1 0 1"),
        ("1 !0, \"a\" ~ /a/ \"b\"", "11 1b"),
    ]);
    check(
        "",
        &[
            ("BEGIN { print 1 < 2 < 3 }", "1: syntax error at <"),
            ("BEGIN { print (1 == 1 == 1) }", "1: syntax error at =="),
            ("BEGIN { print 1/0 }", "1: division by zero"),
            ("BEGIN { x = 1\nx %= 0 }", "2: division by zero"),
            ("BEGIN { 0 || x++; 1 || x++; 1 && x++; 0 && x++; print x }", "2\n"),
            ("BEGIN { a[i++] = i; for (k in a) print k, a[k], i }", "0  1\n"),
        ],
    );
}

#[test]
fn what_looks_like_a_number_is_one() {
    check(
        "10 9 abc 1e1 0 +10\n",
        &[
            ("{ print ($1 < $2), ($1 == $4), ($1 == $6), ($1 < $3) }", "0 1 1 1\n"),
            ("{ print ($1 == \"10\"), ($4 == \"10\"), ($1 \"\" < $2) }", "1 0 1\n"),
            (
                "{ if ($5) print \"yes\"; if ($5 \"\") print \"string\"; if (!$7) print 7 }",
                "string\n7\n",
            ),
            ("{ x = $1; y = $2; print (x > y) }", "1\n"),
            ("{ print ($9 == 0), ($9 == \"\"), (x == 0), (x == \"\") }", "0 1 1 1\n"),
            ("{ split(\"10 9\", a); print (a[1] > a[2]) }", "1\n"),
        ],
    );
    check(
        "2e1000 nan inf . + 0x10 1e\n",
        &[("{ for (i = 1; i <= NF; i++) printf \"%d\", $i == $i + 0; print \"\" }", "0000000\n")],
    );
    check("7\n8\n", &[("{ getline x; print (x > 10) }", "0\n"), ("$0 < 10", "7\n8\n")]);
}

#[test]
fn numbers_are_written_as_the_program_says() {
    check(
        "",
        &[
            ("BEGIN { OFMT = \"%.2f\"; x = 3.14159; print x, x \"\", 17 }", "3.14 3.14159 17\n"),
            (
                "BEGIN { CONVFMT = \"%.3f\"; x = 3.14159; a[x]; for (k in a) print k, x }",
                "3.142 3.14159\n",
            ),
            ("BEGIN { CONVFMT = \"%s\"; x = 0.5 \"\" }", "1: %s can't write a number"),
            ("BEGIN { a[1] = 2; print a[1.0], a[\"1\"], a[\"01\"] }", "2 2 \n"),
        ],
    );
}

#[test]
fn fields_and_the_record() {
    let input = "alice 30 x\n\n  bob\t25  \n";
    check(
        input,
        &[
            ("{ print NF, $1, $NF }", "3 alice x\n0  \n2 bob 25\n"),
            ("{ $2 = \"-\"; print; print NF }", "alice - x\n3\n -\n2\nbob -\n2\n"),
            ("NR == 1 { $5 = 1; print; print NF }", "alice 30 x  1\n5\n"),
            ("NR == 1 { x = $5; print NF; print }", "3\nalice 30 x\n"),
            ("NR == 1 { NF = 2; print; NF++; $3 = 1; print }", "alice 30\nalice 30 1\n"),
            ("NR == 1 { OFS = \"-\"; print; $1 = $1; print }", "alice 30 x\nalice-30-x\n"),
            ("NR == 1 { $0 = \"3 4\"; print NF, $1 * $2, $($1 - 2) }", "2 12 3\n"),
            ("NR == 1 { i = 1; print $i++, i; print $NF-1, $(NF-1), $NF \"\" }", "0 1\n-1 30 x\n"),
            ("NR == 1 { $2++; $2 += 2; print $2--, $2 }", "33 32\n"),
            ("END { print $0, NF, NR }", "  bob\t25   2 3\n"),
            ("{ print $-1 }", "1: no field $-1"),
            ("{ print $\"x\" }", "1: no field $x"),
            ("{ $1e9 = 1 }", "1: too many fields"),
            ("{ NF = -1 }", "1: NF can't be negative"),
        ],
    );
    check("", &[("BEGIN { print NF, $1, $0; $3 = \"x\"; print; print NF }", "0  \n  x\n3\n")]);
}

#[test]
fn fields_are_separated_as_the_program_says() {
    let show = "{ for (i = 1; i <= NF; i++) printf \"<%s>\", $i; print NF }";
    for (separator, input, expected) in [
        ("BEGIN { FS = \":\" }", "a:b::c\n:\nx\n", "<a><b><><c>4\n<><>2\n<x>1\n"),
        ("BEGIN { FS = \"|\" }", "a|b\n", "<a><b>2\n"),
        ("BEGIN { FS = \"é\" }", "aébé\n", "<a><b><>3\n"),
        ("BEGIN { FS = \"\\t\" }", "a b\tc\n", "<a b><c>2\n"),
        ("BEGIN { FS = \", *\" }", "a,  b,c\n", "<a><b><c>3\n"),
        ("BEGIN { FS = \"x*\" }", "axxb\n", "<a><b>2\n"),
        ("BEGIN { FS = \"\" }", "aé \n", "<a><é>< >3\n"),
        ("BEGIN { FS = \"^a\" }", "aab\n", "<><ab>2\n"),
        ("NR == 1 { FS = \":\" }", "a:b c\na:b c\n", "<a:b><c>2\n<a><b c>2\n"),
        ("BEGIN { RS = \"\" }", "\n\na b\nc\n\n\n\nd\n", "<a><b><c>3\n<d>1\n"),
        ("BEGIN { RS = \"\"; FS = \":\" }", "a:b\nc\n\nd", "<a><b><c>3\n<d>1\n"),
        ("BEGIN { RS = \"\"; FS = \"::\" }", "a::b\nc\n", "<a><b><c>3\n"),
        ("BEGIN { RS = \";\" }", "a b;c;;d\n", "<a><b>2\n<c>1\n0\n<d>1\n"),
        ("BEGIN { RS = \"ab\" }", "1a2ab3", "<1>1\n<2>1\n<b3>1\n"),
        ("BEGIN { RS = \"é\" }", "1é2", "<1>1\n<2>1\n"),
        ("NR == 1 { RS = \";\" }", "a\nb;c", "<a>1\n<b>1\n<c>1\n"),
    ] {
        assert_eq!(output(&format!("{separator}\n{show}"), input), expected, "{separator}");
    }
}

#[test]
fn patterns() {
    let input = "1\n2\n3\n4\n5\n";
    check(
        input,
        &[
            ("/3/", "3\n"),
            ("!/3/ && $1 > 1", "2\n4\n5\n"),
            ("NR == 2, NR == 4", "2\n3\n4\n"),
            ("/2/, /2/", "2\n"),
            ("/4/, /1/ { print \"r\" $0 }", "r4\nr5\n"),
            ("/2/,/3/; /3/,/4/", "2\n3\n3\n4\n"),
            ("BEGIN { print 1 } BEGIN { print 2 } END { print 3 } END { print 4 }", "1\n2\n3\n4\n"),
            ("NR == 1 { next } NR == 3 { exit } { print } END { print \"end\" }", "2\nend\n"),
            ("BEGIN { exit } { print } END { print NR }", "0\n"),
            ("END { print NR; exit; print 1 }", "5\n"),
            ("{ x = x $0 } END { print x }", "12345\n"),
            ("/a/ {} ; {n++}\nEND\t{print n}", "5\n"),
        ],
    );
    assert_eq!(run_with("BEGIN { exit 3 } END { exit }", &[], &[]).1, Ok(3));
    assert_eq!(run_with("{ exit $1 + 1 }", &[], &[("stdin", input)]).1, Ok(2));
}

#[test]
fn statements() {
    check(
        "",
        &[
            (
                "BEGIN { while (i < 4) { i++; if (i == 2) continue; if (i == 4) break; print i } }",
                "1\n3\n",
            ),
            ("BEGIN { do { print i++; if (i > 1) break } while (1); print \"x\" }", "0\n1\nx\n"),
            ("BEGIN { do i++; while (i < 5)\nprint i }", "5\n"),
            ("BEGIN { do { i++; if (i < 5) continue } while (i < 9); print i }", "9\n"),
            ("BEGIN { for (i = 0; i < 3; i++) { if (i == 1) continue; print i } }", "0\n2\n"),
            ("BEGIN { for (;;) if (++i > 4) break; print i }", "5\n"),
            (
                "BEGIN { for (i = 0; i < 2; i++) for (j = 0; ; j++) { if (j > i) break; print i, j } }",
                "0 0\n1 0\n1 1\n",
            ),
            ("BEGIN { if (0) print 1; else if (0) print 2; else print 3 }", "3\n"),
            ("BEGIN { if (1) if (0) print 1; else print 2 }", "2\n"),
            ("BEGIN { if (1)\nprint 1\nelse\nprint 2; if (0); else print 3 }", "1\n3\n"),
            ("BEGIN { if (0) { } \n\n else { print 4 } print 5 }", "4\n5\n"),
            ("BEGIN { ;; print 1;; print 2; }", "1\n2\n"),
            (
                "BEGIN { print 1,\n2; x = 1 &&\n0; y = 0 ||\n1; print x \\\n, y # a comment\n}",
                "1 2\n0 1\n",
            ),
            ("BEGIN { while (i++ < 3) ; print i }", "4\n"),
            ("BEGIN\t{\n\tprint 1 }\r\n", "1\n"),
        ],
    );
}

#[test]
fn arrays() {
    check(
        "",
        &[
            ("BEGIN { a[\"b\"]; a[\"a\"]; a[10]; a[9]; for (k in a) print k }", "10\n9\na\nb\n"),
            ("BEGIN { print (1 in a), length(a); a[1]; print (1 in a), length(a) }", "0 0\n1 1\n"),
            (
                "BEGIN { a[1]; a[2]; delete a[1]; print length(a); delete a; print length(a) }",
                "1\n0\n",
            ),
            (
                "BEGIN { a[1,2] = 3; for (k in a) print length(k); print ((1,2) in a), a[1,2] }",
                "3\n1 3\n",
            ),
            (
                "BEGIN { SUBSEP = \":\"; a[1,2]; for (k in a) print k; print (\"1:2\" in a) }",
                "1:2\n1\n",
            ),
            ("BEGIN { a[1]; a[2]; a[3]; for (k in a) { n++; delete a } print n }", "1\n"),
            ("BEGIN { a[1]; for (k in a) { n++; a[k + 1] } print n, length(a) }", "1 2\n"),
            (
                "BEGIN { a[1]; b[1]; b[2]; for (i in a) for (j in b) { if (j == 2) break; print i, j } }",
                "1 1\n",
            ),
            ("BEGIN { a[1]; for (k in a) x = k; print x == \"1\", x + 1 }", "1 2\n"),
            ("BEGIN { a[1] = 1; a[a[1]]++; print a[1] }", "2\n"),
        ],
    );
}

#[test]
fn functions() {
    check(
        "",
        &[
            (
                "function f(n) { return n <= 1 ? 1 : n * f(n - 1) } BEGIN { print f(10) }",
                "3628800\n",
            ),
            ("func f(a, i) { a[1] = i; i = 5 } BEGIN { x = 2; f(b, x); print b[1], x }", "2 2\n"),
            (
                "function f(x) { x = 5; return } BEGIN { v = f(1); print \"[\" v \"]\", v + 0 }",
                "[] 0\n",
            ),
            ("function f(x, l) { l[x]; return length(l) } BEGIN { print f(1), f(2) }", "1 1\n"),
            (
                "function g(a) { a[1]++ } function f(a) { g(a); g(a) } BEGIN { f(z); print z[1] }",
                "2\n",
            ),
            (
                "function f(a, k) { for (k in a) return k } BEGIN { z[7]; z[8]; print f(z) f(z) }",
                "77\n",
            ),
            ("function f(a) { return length(a) } BEGIN { print f(x); x[1] }", "0\n"),
            ("function f(a) { return length(a) } BEGIN { print f(\"abc\") }", "3\n"),
            ("function f(a,\n b)\n{ return a - b }\nBEGIN { print f(3,\n1), f(3) }", "2 3\n"),
            ("function f(x) { return x ~ /a/ } BEGIN { print f(\"a\") f(\"b\") }", "10\n"),
            (
                "function a(m, n) { if (m == 0) return n + 1; if (n == 0) return a(m - 1, 1)\nreturn a(m - 1, a(m, n - 1)) } BEGIN { print a(2, 3) }",
                "9\n",
            ),
            ("function f() { exit 1 } BEGIN { f(); print 1 } END { print 2 }", "2\n"),
        ],
    );
}

#[test]
fn a_name_is_one_kind_of_thing() {
    check(
        "",
        &[
            ("BEGIN { x = 1\nx[1] = 2 }", "2: x is both an array and a variable"),
            (
                "function f(a) { a[1] }\nBEGIN { y = 1; f(y) }",
                "2: a is both an array and a variable",
            ),
            ("function f(a) { a[1] } BEGIN { f(1) }", "1: a is both an array and a variable"),
            (
                "function f(a) { g(a) } function g(b) { b[1] } BEGIN { f(x); x++ }",
                "1: b is both an array and a variable",
            ),
            ("BEGIN { f(1) }", "1: the function f isn't defined"),
            ("function f(a) { }\nBEGIN { f(1, 2) }", "2: too many arguments for f"),
            ("function f(a) { } BEGIN { f = 1 }", "1: f is both a function and a variable"),
            ("function f(a) { } function f(b) { }", "1: the function f is defined twice"),
            ("function f(a, a) { }", "1: a parameter is there twice"),
            ("BEGIN { NR[1] }", "1: NR is both an array and a variable"),
            ("BEGIN { print ARGV }", "1: ARGV is both an array and a variable"),
        ],
    );
}

#[test]
fn functions_for_strings() {
    check_print(&[
        ("length(\"héllo\"), length(12345), length(1/4), length()", "5 5 4 0"),
        ("substr(\"héllo\", 2, 3), substr(\"hello\", 4) \"|\" substr(\"hello\", 9)", "éll lo|"),
        (
            "substr(\"hello\", 0, 2), substr(\"hello\", -1, 3), substr(\"hello\", 2, -1) \"|\"",
            "he hel |",
        ),
        ("substr(\"hello\", 1.9, 2.9), substr(\"hello\", 2, 1e30), substr(\"\", 1, 1)", "he ello "),
        (
            "index(\"héllo\", \"l\"), index(\"a\", \"b\"), index(\"a\", \"\"), index(\"\", \"\")",
            "3 0 1 0",
        ),
        (
            "match(\"héoob\", /o+/), RSTART, RLENGTH, match(\"x\", \"y\"), RSTART, RLENGTH",
            "3 3 2 0 0 -1",
        ),
        ("match(\"ab\", /x*/), RLENGTH", "1 0"),
        ("toupper(\"aé1ß\") tolower(\"AÉ1\")", "AÉ1ßaé1"),
        ("utf(945) utf(65), utf(1114112)", "αA \u{fffd}"),
        ("int(3.9), int(-3.9), int(\"4x\"), int(1e300) == 1e300", "3 -3 4 1"),
        ("sprintf(\"%s-%d\", \"a\", 5) \"x\", length \"x\"", "a-5x 0x"),
    ]);
}

#[test]
fn split() {
    let show = "for (i = 1; i <= n; i++) printf \"<%s>\", a[i]; print n, length(a) }";
    for (call, expected) in [
        ("split(\"  a b  \", a)", "<a><b>2 2\n"),
        ("split(\"a.b.c\", a, \".\")", "<a><b><c>3 3\n"),
        ("split(\"a1b22c\", a, /[0-9]+/)", "<a><b><c>3 3\n"),
        ("split(\"a1b22c\", a, \"[0-9]+\")", "<a><b><c>3 3\n"),
        ("split(\"a1b\", a, /1/)", "<a><b>2 2\n"),
        ("split(\"aé\", a, \"\")", "<a><é>2 2\n"),
        ("split(\"\", a)", "0 0\n"),
        ("split(\"\", a, /x/)", "0 0\n"),
        ("split(\"xax\", a, /x/)", "<><a><>3 3\n"),
        ("split(\"a b\", a, \" \")", "<a><b>2 2\n"),
    ] {
        let program = format!("BEGIN {{ a[9]; n = {call}; {show}");
        assert_eq!(output(&program, ""), expected, "{call}");
    }
    check("", &[("BEGIN { a[1] = \"x y\"; n = split(a[1], a); print n, a[1], a[2] }", "2 x y\n")]);
}

#[test]
fn substitution() {
    for (call, text, expected) in [
        ("sub(/l/, \"L\", s)", "hello", "1 heLlo"),
        ("gsub(/l/, \"[&]\", s)", "hello", "2 he[l][l]o"),
        ("gsub(\"l\", \"\\\\&\", s)", "hello", "2 he&&o"),
        ("gsub(/l/, \"\\\\\\\\&\", s)", "hello", "2 he\\l\\lo"),
        ("gsub(/l/, \"\\\\\\\\\\\\&\", s)", "hello", "2 he\\&\\&o"),
        ("gsub(/l/, \"\\\\a\\\\\", s)", "hello", "2 he\\a\\\\a\\o"),
        ("gsub(/x*/, \"-\", s)", "ab", "3 -a-b-"),
        ("gsub(/b*/, \"-\", s)", "abbc", "3 -a-c-"),
        ("gsub(/^a/, \"x\", s)", "aaa", "1 xaa"),
        ("gsub(/$/, \"x\", s)", "ab", "1 abx"),
        ("gsub(//, \"-\", s)", "aé", "3 -a-é-"),
        ("sub(/z/, \"-\", s)", "ab", "0 ab"),
        ("gsub(/ana/, \"[&]\", s)", "banana", "1 b[ana]na"),
    ] {
        let program = format!("BEGIN {{ s = \"{text}\"; n = {call}; print n, s }}");
        assert_eq!(output(&program, ""), format!("{expected}\n"), "{call}");
    }
    check(
        "a b a\n",
        &[
            ("{ print gsub(/a/, \"x\"), $0, $1, NF }", "2 x b x x 3\n"),
            ("{ sub(/a/, \"x y\", $3); print; print NF }", "a b x y\n3\n"),
            ("{ gsub(/z/, \"x\", $5); print NF }", "3\n"),
            ("{ gsub(/a/, \"b\", x[$1]); print length(x) }", "1\n"),
        ],
    );
}

#[test]
fn expressions_for_strings() {
    check_print(&[
        (r#""a+b" ~ /a\+b/, "a/b" ~ /a\/b/, "tab\t" ~ /\t$/, "]" ~ /[\]]/"#, "1 1 1 1"),
        (r#""a-b" ~ /a[-]b/, "-" ~ /[a-]/, "b" ~ /[a-]/, "x" ~ /[^-]/, "-" ~ /[^-]/"#, "1 1 0 1 0"),
        (r#""b" ~ /[a-c]/, "-" ~ /[a\-c]/, "b" ~ /[a\-c]/, "[" ~ /[[]/"#, "1 1 0 1"),
        (
            r#""A" ~ /\101/, "é" ~ /[\300-\370]/, "é" ~ /\xe9/, "." ~ /\056/, "x" ~ /\056/"#,
            "1 1 1 1 0",
        ),
        (r#""ab" ~ /a()b/, "" ~ //, "a" ~ x, "n" ~ /\n/, "\n" ~ /\n/, "\b" ~ /\b/"#, "1 1 1 0 1 1"),
        (r#""a\nb" ~ /^b/, "a\nb" ~ /a$/, "a\nb" ~ /a.b/, "a\nb" ~ /a[^x]b/"#, "0 0 1 1"),
        (r#""a.c" ~ "a\\.c", "abc" ~ "a\\.c", "é" ~ /^.$/, "=" ~ /=/"#, "1 0 1 1"),
    ]);
    check(
        "a=b\n",
        &[
            ("/=b/", "a=b\n"),
            ("{ x = 6; x /= 2; print x / 3 / 1 }", "1\n"),
            ("/(/", "1: unmatched ( in /(/"),
            ("BEGIN { s = \"[x\"; print 1 ~ s }", "1: unmatched [ in the expression [x"),
            ("{ x = \"^\" $0 \"$\"; print $0 ~ x, \"xa=b\" ~ x }", "1 0\n"),
        ],
    );
}

#[test]
fn formats() {
    check(
        "",
        &[
            (
                "BEGIN { printf \"%5d|%-5d|%05d|%+d|% d|%x|%#X|%o|%i\\n\", 42, 42, 42, 42, 42, 255, 255, 8, -3.9 }",
                "   42|42   |00042|+42| 42|ff|0XFF|10|-3\n",
            ),
            (
                "BEGIN { printf \"%s|%5s|%-5s|%.2s|%5.1f|%e|%g|%G%%\\n\", 0.1, \"é\", \"é\", \"éab\", 3.14159, 12345.678, 0.0001, 1e-10 }",
                "0.1|    é|é    |éa|  3.1|1.234568e+04|0.0001|1E-10%\n",
            ),
            (
                "BEGIN { printf \"%c%c%c%3c|\", 65, \"hello\", 233, \"xy\"; printf \"%c\", \"\" }",
                "Ahé  x|",
            ),
            (
                "BEGIN { printf \"%*d|%-*d|%.*f|%*d|\", 4, 1, 4, 1, 2, 3.14159, -3, 1 }",
                "   1|1   |3.14|1  |",
            ),
            (
                "BEGIN { printf \"%ld %hd %lu %u\\n\", 3000000000, 70000, 5, -1 }",
                "3000000000 70000 5 18446744073709551615\n",
            ),
            (
                "BEGIN { printf \"%d %d\\n\", 1e30, -1e30 }",
                "9223372036854774784 -9223372036854775808\n",
            ),
            ("BEGIN { printf(\"%s %s\\n\", \"a\", \"b\", c++); print c }", "a b\n1\n"),
            ("BEGIN { printf \"%d %d\", 1 }", "1: not enough arguments for the format"),
            ("BEGIN { printf \"%z\", 1 }", "1: %z is no conversion"),
            ("BEGIN { printf \"%5\", 1 }", "1: a conversion without its letter"),
            ("BEGIN { printf \"%99999999d\", 1 }", "1: too wide a conversion"),
            ("BEGIN { printf }", "1: printf without a format"),
        ],
    );
    check("65 a\n", &[("{ printf \"%c%c\\n\", $1, $2 }", "Aa\n")]);
}

#[test]
fn mathematics() {
    check_print(&[
        ("sqrt(16), exp(0), log(1), sin(0), cos(0), atan2(0, -1)", "4 1 0 0 1 3.14159"),
        ("2^0.5, 10^15, (-2)^3, 0^0", "1.41421 1000000000000000 -8 1"),
        ("srand(5), srand(), srand()", "1 5 1234"),
    ]);
    let same = "BEGIN { a = rand(); b = rand(); srand(1); print a == rand(), b == rand(), a == b }";
    check("", &[(same, "1 1 0\n")]);
    let within = "BEGIN { for (; i < 500; i++) { x = rand(); n += x > 0 && x < 1; s += x }\nprint n, (s > 200 && s < 300) }";
    check("", &[(within, "500 1\n")]);
    let (log, _) = run_with("BEGIN { x = log(-1); y = exp(1000); z = sqrt(-1) }", &[], &[]);
    assert_eq!(
        log,
        ["warn log is out of range", "warn exp is out of range", "warn sqrt is out of range"]
    );
}

#[test]
fn operands() {
    let files = [("f", "1\n2\n"), ("g", "3\n4"), ("stdin", "in\n"), ("a==b", "e\n")];
    for (program, operands, expected) in [
        (
            "{ print FILENAME, NR, FNR, $0 }",
            &["f", "g"][..],
            "f 1 1 1\nf 2 2 2\ng 3 1 3\ng 4 2 4\n",
        ),
        ("{ print FILENAME $0 }", &[], "in\n"),
        ("{ print x $0 }", &["x=a\\tb"], "a\tbin\n"),
        ("{ print x $0 } END { print x }", &["x=a", "f", "x=b", "-", "x=c"], "a1\na2\nbin\nc\n"),
        ("{ print }", &["", "a==b", ""], "e\n"),
        ("FNR == 1 { print; nextfile }", &["f", "g"], "1\n3\n"),
        ("BEGIN { for (i = 0; i < ARGC; i++) print ARGV[i] }", &["f", "x=1"], "awk\nf\nx=1\n"),
        ("BEGIN { ARGV[1] = \"g\"; ARGC = 2 } { print }", &["f", "f"], "3\n4\n"),
        ("BEGIN { delete ARGV[1] } { print }", &["f", "g"], "3\n4\n"),
        ("BEGIN { ARGV[ARGC++] = \"g\" } { print }", &["f"], "1\n2\n3\n4\n"),
        ("BEGIN { while (getline > 0) n += $1; print n, NR, FNR }", &["f", "g"], "10 4 2\n"),
        ("BEGIN { getline; print x, $0 }", &["x=5", "f"], "5 1\n"),
        ("BEGIN { NR = 10 } { print NR }", &["f"], "11\n12\n"),
        ("{ print }", &["f", "none", "g"], "1\n2\nnone: does not exist"),
        ("{ print }", &["ARGV=1"], "ARGV is an array"),
        ("BEGIN { print ENVIRON[\"home\"] }", &[], "/usr/glenda\n"),
    ] {
        let (log, result) = run_with(program, operands, &files);
        let mut out: String = log.iter().filter_map(|line| line.strip_prefix("out ")).collect();
        out += &result.err().map(|err| err.to_string()).unwrap_or_default();
        assert_eq!(out, expected, "{program} {operands:?}");
    }
    let broken = run_with("{ print }", &["f"], &[("f", "broken")]);
    assert_eq!(broken.1, Err(Error::new("f: i/o error")));
}

#[test]
fn getline() {
    let input = "a b c\nd e\nf\n";
    let files = [("stdin", input), ("f", "1 2\n3\n"), ("bad", "broken")];
    for (program, expected) in [
        ("NR == 1 { r = getline; print r, $1, NF, NR, FNR }", "1 d 2 2 2\n"),
        ("NR == 1 { r = getline x; print r, x, $1, NF, NR, FNR }", "1 d e a 3 2 2\n"),
        ("NR == 1 { r = getline < \"f\"; print r, $1, NF, NR }", "1 1 2 1\n"),
        ("NR == 1 { r = getline x < \"f\"; print r, x, $1, NR }", "1 1 2 a 1\n"),
        ("NR == 1 { r = \"say x y\" | getline; print r, $1, NF, NR }", "1 x 2 1\n"),
        ("NR == 1 { r = \"say x y\" | getline q[1]; print r, q[1], NR }", "1 x y 1\n"),
        (
            "BEGIN { while ((getline l < \"f\") > 0) print l; print getline l < \"f\" }",
            "1 2\n3\n0\n",
        ),
        ("BEGIN { while (\"say 1\" | getline > 0) print; print close(\"say 1\") }", "1\n0\n"),
        ("BEGIN { \"say \" \"date\" | getline; print }", "date\n"),
        ("BEGIN { print getline x < \"none\", x; print (getline < \"bad\") }", "-1 \n-1\n"),
        ("BEGIN { getline < \"f\"; close(\"f\"); getline < \"f\"; print }", "1 2\n"),
        (
            "BEGIN { getline < \"-\"; print; getline < \"/dev/stdin\"; print } { print }",
            "a b c\nd e\nf\n",
        ),
        ("NR == 1 { getline $2; print; print NF }", "a d e c\n3\n"),
        ("END { print getline, $1 }", "0 f\n"),
        ("BEGIN { getline x < \"\" }", "1: an empty name for a file or command"),
        ("BEGIN { i = 1; getline a[i++] < \"f\"; print a[1], i }", "1 2 2\n"),
    ] {
        let (log, result) = run_with(program, &[], &files);
        let mut out: String = log.iter().filter_map(|line| line.strip_prefix("out ")).collect();
        out += &result.err().map(|err| err.to_string()).unwrap_or_default();
        assert_eq!(out, expected, "{program}");
    }
}

#[test]
fn files_and_commands() {
    let written = |program: &str| run_with(program, &[], &[("f", "old\n"), ("stdin", "1\n2\n")]);
    let (log, result) = written(
        "BEGIN { print 1 > \"f\"; print 2 > \"f\"; print 3 >> \"f\"; close(\"f\")
        while ((getline x < \"f\") > 0) print x; close(\"f\"); print 4 >> \"f\"; close(\"f\")
        while ((getline x < \"f\") > 0) n++; print n }",
    );
    assert_eq!((log.concat(), result), ("out 1\n2\n3\nout 4\n".into(), Ok(0)));
    let (log, _) = written("{ print | \"sort\" } END { print \"last\" }");
    assert_eq!(log, ["start sort", "out last\n", "sort read 1\n2\n"]);
    let (log, _) = written("BEGIN { print 1; print 2 | \"a\" \"b\" }");
    assert!(log.is_empty());
    let (log, _) = written("BEGIN { print 1; print 2 | (\"a\" \"b\"); print close(\"ab\") }");
    assert_eq!(log, ["out 1\n", "start ab", "ab read 2\n", "out 0\n"]);
    let (log, _) =
        written("BEGIN { print 1; r = system(\"end 3\"); print r; print system(\"end x\") }");
    assert_eq!(log, ["out 1\n", "run end 3", "out 3\n", "run end x", "out 1\n"]);
    let (log, _) =
        written("BEGIN { print 1 | \"end 4\"; print close(\"end 4\"), close(\"end 4\") }");
    assert_eq!(log, ["start end 4", "end 4 read 1\n", "out 4 -1\n"]);
    let (log, _) =
        written("BEGIN { print 1; fflush(); print 2; print fflush(\"x\"); fflush(\"\") }");
    assert_eq!(log, ["out 1\n", "out 2\n-1\n"]);
    let (log, _) =
        written("BEGIN { print 1; print 2 > \"/dev/stderr\"; print 3 > \"/dev/stdout\" }");
    assert_eq!(log, ["err 2\n", "out 1\n3\n"]);
    let (log, _) = written("{ print } END { getline x < \"f\"; print x }");
    assert_eq!(log, ["out 1\n2\n", "out old\n"]);
    let (log, result) = written("BEGIN { print 1; print 2 > \"/no\"; print 3 }");
    assert_eq!(
        (log.concat(), result),
        ("out 1\n".into(), Err(Error::at(1, "/no: permission denied")))
    );
}

#[test]
fn print() {
    check(
        "a b\n",
        &[
            (
                "{ print; print($1); print($1, $2); print($1)($2); print $1, $2 }",
                "a b\na\na b\nab\na b\n",
            ),
            ("BEGIN { OFS = \"-\"; ORS = \"|\"; print 1, 2; print }", "1-2||"),
            ("{ print (1 > 2) ? \"y\" : \"n\", 5 }", "n 5\n"),
            ("{ print (1, 2) in x, (1)(2) }", "0 12\n"),
            ("{ print(1, 2) > \"/dev/stdout\"; print 3, 4 > \"/dev/stdout\" }", "1 2\n3 4\n"),
            ("{ printf(\"%s\", 1); printf \"%s\\n\", 2 }", "12\n"),
            ("{ x[1] = 2; print x[1 > 0], length(1 > 2) }", "2 1\n"),
        ],
    );
    for wrong in
        ["print (1)(2, 3)", "print (1, 2)(3)", "print -(1, 2)", "print (1, 2), 3", "x = (1, 2)"]
    {
        assert!(Program::parse(format!("{{ {wrong} }}").as_bytes(), false).is_err(), "{wrong}");
    }
}

#[test]
fn what_is_wrong_is_said_with_its_line() {
    check(
        "",
        &[
            ("BEGIN {\nprint 1 +\n}", "2: syntax error at the end of the line"),
            ("BEGIN { print 1", "1: syntax error at the end of the program"),
            ("BEGIN { print \"a\nb\" }", "1: a string without its end"),
            ("\n\n/a", "3: a regular expression without its end"),
            ("BEGIN { @ }", "1: a character that means nothing"),
            ("BEGIN { next }", "1: next outside the rules for records"),
            ("function f() { nextfile }", "1: next outside the rules for records"),
            ("BEGIN { return }", "1: return outside a function"),
            ("BEGIN { break }", "1: break or continue outside a loop"),
            ("BEGIN { if (1) { continue } }", "1: break or continue outside a loop"),
            ("BEGIN { substr(\"a\") }", "1: a function with too few or too many arguments"),
            ("BEGIN { int }", "1: syntax error at }"),
            ("BEGIN { sub(/a/, \"b\", 3) }", "1: syntax error at 3"),
            ("BEGIN { a[] = 1 }", "1: an element without a subscript"),
            ("BEGIN\n{ print }", "1: syntax error at the end of the line"),
            ("{ print } }", "1: syntax error at }"),
            (
                "BEGIN { x = 1;\n\n x = \"a\\\nb\"; print x; print 1 / 0 }",
                "ab\n4: division by zero",
            ),
        ],
    );
}

#[test]
fn a_safe_program_has_no_commands_and_files() {
    for wrong in [
        "print > \"f\"",
        "print >> \"f\"",
        "print | \"f\"",
        "getline < \"f\"",
        "\"f\" | getline",
        "system(\"f\")",
        "printf \"a\" > \"f\"",
    ] {
        let result = Program::parse(format!("{{ {wrong} }}").as_bytes(), true);
        assert_eq!(
            result.err(),
            Some(Error::at(1, "commands and files aren't allowed")),
            "{wrong}"
        );
    }
    assert!(Program::parse(b"{ getline; getline x; print x > 1 ? 2 : 3 }", true).is_err());
    assert!(
        Program::parse(b"{ getline; getline x; print (x > 1); close(\"f\"); fflush() }", true)
            .is_ok()
    );
}

/// Output that fails is an error whenever that is found out, and none of the input.
#[test]
fn output_that_fails() {
    let many: String = (0..5000).map(|n| format!("{n}\n")).collect();
    let files = [("many", &many[..])];
    let loops = "BEGIN { while ((getline x < \"many\") > 0) print x > \"/full\"; print \"read\" }";
    let failed = |line, message: &str| Err(Error { line, message: message.into() });
    assert_eq!(run_with(loops, &[], &files), (vec![], failed(Some(1), "/full: no space")));
    let (_, result) = run_with("{ print > \"/full\" }", &["few"], &[("few", "ab\ncd\nef\n")]);
    assert_eq!(result, failed(None, "/full: no space"));
    let end = "BEGIN { print 1; printf \"\" > \"/full\"; printf \"\" > \"/full2\"
               print 2 > \"/full\"; print 3 > \"/full2\"; exit 3 }";
    let (log, result) = run_with(end, &[], &[]);
    assert_eq!(result, failed(None, "/full: no space"));
    assert_eq!(log, ["out 1\n", "warn /full2: no space"]);
    let flushed = "BEGIN { print 2 > \"/full\"; fflush(\"/full\"); print 1 }";
    assert_eq!(run_with(flushed, &[], &[]), (vec![], failed(Some(1), "/full: no space")));
    let closed = "BEGIN { print 2 > \"/full\"; print close(\"/full\") }";
    let (log, result) = run_with(closed, &[], &[]);
    assert_eq!(
        (&log[..], result),
        (&["warn /full: no space".into(), "out -1\n".into()][..], Ok(0))
    );
}

/// Every way on which an error of output that was kept back comes out: the program ends there, and
/// nothing after it is done.
#[test]
fn output_that_failed_before() {
    let of_file = [
        "system(\"next\")",
        "\"next\" | getline",
        "getline x < \"few\"",
        "getline x < \"-\"",
        "print 1 > \"other\"",
        "fflush()",
        "for (;;) print \"a long line of text\" > \"/full\"",
        "getline",
        "exit 3",
    ];
    let files = [("few", "a\n")];
    for what in of_file {
        let program = format!("BEGIN {{ print 2 > \"/full\"; {what}; print \"after\" }}");
        let (log, result) = run_with(&program, &["few"], &files);
        let err = result.expect_err(what);
        assert_eq!((&log[..], &err.message[..]), (&[][..], "/full: no space"), "{what}");
        assert_eq!(err.line.is_some(), what != "exit 3", "{what}");
    }
    let files = [("few", "a\n"), ("/dev/full", "")];
    for what in of_file.into_iter().chain(["fflush(\"/dev/stdout\")"]) {
        let what = what.replace("\"/full\"", "\"/dev/stdout\"");
        let program = format!("BEGIN {{ print 2; {what}; print \"after\" }}");
        let (log, result) = run_with(&program, &["few"], &files);
        let err = result.expect_err(&what);
        assert_eq!((&log[..], &err.message[..]), (&[][..], "stdout: no space"), "{what}");
        assert_eq!(err.line.is_some(), what != "exit 3", "{what}");
    }
    let failed = "BEGIN { printf \"\" > \"/full\"; printf \"\" > \"/full2\"; printf \"\" | \"next\"
                   print 1 > \"/full\"; print 2 > \"/full2\"; print 3 | \"next\"; x = 1 / 0 }";
    let (log, result) = run_with(failed, &[], &[]);
    assert_eq!(result.expect_err("it divides").message, "division by zero");
    assert_eq!(
        log,
        ["start next", "warn /full2: no space", "next read 3\n", "warn /full: no space"]
    );
    let names = "BEGIN { n = \"/full\"; printf \"\" > n; printf \"\" | n; print 1 > n; print 1 | n
                  print close(n), close(n) }";
    let (log, result) = run_with(names, &[], &[]);
    assert_eq!((log.last().map(|line| &line[..]), result), (Some("out -1 -1\n"), Ok(0)));
}

/// One name for several streams, and when what is kept back is written.
#[test]
fn streams_with_one_name() {
    let both = "BEGIN { print 1 > \"say x\"; print 2 | \"say x\"; close(\"say x\")
                \"say x\" | getline a; getline b < \"say x\"; print a, b }";
    let expected = ["start say x", "say x read 2\n", "start say x", "out x 1\n"];
    assert_eq!(run_with(both, &[], &[]).0, expected);
    let flushed = "BEGIN { print 1 > \"f\"; x = fflush(\"f\"); getline y < \"f\"; print x, y }";
    assert_eq!(run_with(flushed, &[], &[]).0, ["out 0 1\n"]);
    let to = "BEGIN { print \"say x\" | getline }";
    let (log, _) = run_with(to, &[], &[("stdin", "a\n")]);
    assert_eq!(log, ["start 1", "1 read say x\n"]);
    let (log, _) = run_with("{ print }", &[], &[("stdin", "ab\ncd\nefgh\n")]);
    assert!(log.len() > 1 && log[0].starts_with("out ab"), "{log:?}");
}

/// Rows that show what only a certain order of steps gets wrong.
#[test]
fn what_is_easily_broken() {
    check(
        "a\nb::c\n\nd\n",
        &[
            ("BEGIN { FS = \"::\" } { print NF; RS = \"\" }", "1\n2\n1\n"),
            ("BEGIN { OFMT = \"%.2f\"; printf \"%s\\n\", 3.14159 }", "3.14159\n"),
            ("BEGIN { $0 = \"x\"; $1 = \"9\"; print ($0 < 10) }", "1\n"),
            (
                "function f(a, k) { for (k in a) return k }
                 BEGIN { z[1]; z[2]; for (k in z) print k f(z) }",
                "11\n21\n",
            ),
            ("BEGIN { printf \"%.0c%d\\n\", \"ab\", log(-1) }", "a0\n"),
            (
                "BEGIN { n = split(\"a b c a c b b a c\", p, \" \")
                 for (i = 1; i <= n; i++) printf \"%d\", match(\"abc\", p[i]); print \"\" }",
                "123132213\n",
            ),
            ("BEGIN { RS = \"\"; FS = \"a)|(b\" } { print NF }", "unmatched ) in FS"),
            ("BEGIN { print (1, 2) ^ 3 }", "1: syntax error at ^"),
            ("BEGIN { for (k in a { } }", "1: syntax error at {"),
            ("BEGIN { for (;;break) { } }", "1: syntax error at break"),
            ("{ for (;;next) { } }", "1: syntax error at next"),
            ("{ for (;;nextfile) { } }", "1: syntax error at nextfile"),
            ("function f() { for (;;return) { } }", "1: syntax error at return"),
            ("BEGIN { while (1) for (;;continue) { } }", "1: syntax error at continue"),
            ("BEGIN { while (1) for (exit;;) { } }", "1: syntax error at exit"),
            ("BEGIN {\n\nf = 1 }\nfunction f() { }", "4: f is both a function and a variable"),
        ],
    );
    let split = ["a".repeat(8), "é".into(), "b".into()].concat();
    let program = "BEGIN { RS = \"é\" } { print length() }";
    for start in 0..8 {
        let expected = format!("{}\n1\n", 8 - start);
        assert_eq!(output(program, &split[start..]), expected);
    }
}

/// The time and the stack are bounded, whatever the program is.
#[test]
#[cfg_attr(miri, ignore = "slow")]
fn deep_programs() {
    let deep = |start: &str, end: &str, count: usize| {
        let program =
            ["BEGIN { x = ", &start.repeat(count), "1", &end.repeat(count), " }"].concat();
        Program::parse(program.as_bytes(), false).err().map(|err| err.message)
    };
    let refused = Some("too much within each other".into());
    for (start, end) in [
        ("(", ")"),
        ("- ", ""),
        ("$", ""),
        ("a[", "]"),
        ("1?", ":1"),
        ("2^", ""),
        ("y=", ""),
        ("!", ""),
        ("f(", ")"),
        ("getline < ", ""),
    ] {
        assert_eq!(deep(start, end, 100_000 / start.len()), refused, "{start}");
    }
    let target = ["BEGIN { print 1 > ", &"getline < ".repeat(50_000), "1 }"].concat();
    let result = Program::parse(target.as_bytes(), false);
    assert_eq!(result.err().map(|err| err.message), refused);
    let statements = ["BEGIN ", &"{".repeat(10_000), &"}".repeat(10_000)].concat();
    assert!(Program::parse(statements.as_bytes(), false).is_err());
    let long = ["BEGIN { x = 1", &" + 1".repeat(5000), "; print x }"].concat();
    assert_eq!(output(&long, ""), "5001\n");
    let elses = ["BEGIN { if (0) x", &" ; else if (0) x".repeat(5000), "; else print 1 }"].concat();
    assert_eq!(output(&elses, ""), "1\n");
    let calls = "function f(n) { return n ? 1 + f(n - 1) : 0 } BEGIN { print f(50000); f(-1) }";
    assert_eq!(output(calls, ""), "50000\n1: too many calls within each other");
}

/// The splitmix64 generator.
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % bound as u64) as usize
    }
}

/// Programs without loops, so that each ends.
#[test]
fn random_programs_never_panic() {
    let words = [
        "{",
        "}",
        "(",
        ")",
        "[",
        "]",
        ";",
        "\n",
        ",",
        "$",
        "+",
        "-",
        "*",
        "/",
        "%",
        "^",
        "!",
        "~",
        "<",
        ">",
        "=",
        "==",
        "+=",
        "++",
        "--",
        "&&",
        "||",
        "?",
        ":",
        "|",
        ">>",
        "/x*/",
        "\"a b\"",
        "\"%d%s\"",
        "1",
        "0",
        "2.5",
        "x",
        "y",
        "a",
        "a[1]",
        "NF",
        "$0",
        "$2",
        "BEGIN",
        "END",
        "if",
        "else",
        "print",
        "printf",
        "getline",
        "in",
        "delete",
        "next",
        "exit",
        "split",
        "sub",
        "gsub",
        "substr",
        "length",
        "match",
        "sprintf",
        "index",
        "tolower",
        "f(",
        "function f(p,q)",
        "return",
        "(1,2)",
        "FS",
        "RS",
        "x=",
        "print x",
        "{print",
        "nextfile",
        "int(",
        "close(",
        "srand()",
        "for(k in a)",
        "do",
        "break",
    ];
    let mut random = Random(7);
    let mut ran = 0;
    for _ in 0..if cfg!(miri) { 60 } else { 60_000 } {
        let mut program = String::new();
        if random.below(2) == 0 {
            program += "BEGIN { x = ";
        }
        for _ in 0..random.below(10) {
            program += words[random.below(words.len())];
            program += " ";
        }
        if program.starts_with("BEGIN") {
            program += "}";
        }
        let (_, result) = run_with(&program, &[], &[("stdin", "a b 3\n\n1 2\n")]);
        ran += usize::from(result.is_ok());
    }
    assert!(cfg!(miri) || ran > 1000, "{ran}");
}

#[test]
fn small_parts() {
    assert_eq!(assignment(b"a=b=c"), Some((&b"a"[..], &b"b=c"[..])));
    assert_eq!(assignment(b"_a1="), Some((&b"_a1"[..], &b""[..])));
    for not in ["a==b", "1a=b", "=b", "a", "", "a b=c", "/a=b"] {
        assert_eq!(assignment(not.as_bytes()), None, "{not}");
    }
    assert_eq!(["", "3", "0", "-1", "sort: no", "|"].map(status), [0.0, 3.0, 0.0, 1.0, 1.0, 1.0]);
    assert!(!Value::Unset.is_true() && Value::text(&b"0"[..]).is_true());
}
