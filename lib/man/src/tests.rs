use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::string::{String, ToString};
use std::vec::Vec;
use std::{eprintln, format, fs, vec};

use crate::text::{arguments, plain};
use crate::{Setter, format, names};

/// What a page with `body` after its head is, without its first line, in lines of 30 characters.
fn set(body: &str) -> String {
    let text = format(&format!(".TH X 1\n{body}"), 30);
    text.strip_prefix("X(1)          r9          X(1)\n").expect("the head").to_string()
}

#[test]
fn escapes() {
    assert_eq!(plain(r"a\-b \e \&.x \|\^\%y \fBz\fP \*R \(em"), "a-b \\ .x y z (Reg.) —");
    assert_eq!(plain("a\\ b"), "a\u{a0}b");
    assert_eq!(plain("a \\\" comment"), "a ");
    assert_eq!(plain("\\"), "");
    assert_eq!(plain("\\f"), "");
    assert_eq!(plain("\\(e"), "e");
}

#[test]
fn words_of_requests() {
    assert_eq!(arguments("a  b\tc "), ["a", "b", "c"]);
    assert_eq!(arguments(r#""a b" c"#), ["a b", "c"]);
    assert_eq!(arguments(r#""say ""x""" y"#), ["say \"x\"", "y"]);
    assert_eq!(arguments(r#""" b"#), ["", "b"]);
    assert_eq!(arguments(r#""a b"#), ["a b"]);
    assert_eq!(arguments(r"a\ b c\\ d"), ["a\u{a0}b", "c\\", "d"]);
    assert_eq!(arguments("a \\\" b"), ["a"]);
}

#[test]
fn paragraphs_are_filled() {
    let text = "one two three four five six\nseven eight\n.PP\nnine";
    assert_eq!(set(text), "     one two three four five\n     six seven eight\n\n     nine\n");
    assert_eq!(
        set("a

b
  c d
e"),
        "     a

     b
       c d e
"
    );
    let long = "x".repeat(40);
    assert_eq!(set(&format!("a {long} b")), format!("     a\n     {long}\n     b\n"));
}

#[test]
fn headings() {
    let text = ".SH ONE\na\n.SS Part of it\nb\n.PP\nc\n.SH \"TWO WORDS\"\nd";
    let set = set(text);
    assert_eq!(set, "\nONE\n     a\n\n   Part of it\n     b\n\n     c\n\nTWO WORDS\n     d\n");
}

#[test]
fn tags() {
    let text =
        ".TP\n.B -a\nis short\nand goes on for more lines\n.TP\n.BI -long \" word\"\nis long";
    let expected = "\n     -a   is short and goes on\n          for more lines\n\n     -long word\n          is long\n";
    assert_eq!(set(text), expected);
    assert_eq!(set(".TP 3\nab\nc\n.TP\nabc\nd"), "\n     ab c\n\n     abc\n        d\n");
    assert_eq!(set(".IP a 4\nb\n.IP\nc"), "\n     a   b\n\n         c\n");
    assert_eq!(set(".SH A\n.TP\nb\nc"), "\nA\n     b    c\n");
    assert_eq!(
        set("x\n.TF four\n.TP\na\nb\n.TP\nfour\nc"),
        "     x\n\n     a     b\n     four  c\n"
    );
    assert_eq!(set(".TP 9\na\nb\n.TP 0\nc\nd"), "\n     a        b\n\n     c    d\n");
    assert_eq!(
        set(".HP 4\none two three four five six seven"),
        "\n     one two three four five\n         six seven\n"
    );
}

#[test]
fn edges() {
    let text = ".TP\na\nb\n.RS\n.TP 3\nc\nd\n.PP\ne\n.RE\n.TP\nf\ng\n.PP\nh\n.RE\n";
    let expected = "
     a    b

          c  d

          e

     f    g

     h
";
    assert_eq!(set(text), expected);
}

#[test]
fn fonts_are_joined_and_literals_quoted() {
    assert_eq!(set(".BR cat (1),\n.IR x y z\n.B a b\n.I c"), "     cat(1), xyz a b c\n");
    assert_eq!(set(".L a b\n.LR a .\n.RL ( a )\n.L\nc"), "     `a b' `a'. (`a') c\n");
    assert_eq!(set(".B\na b\n.SM\nc"), "     a b c\n");
    assert_eq!(set("a\\c\n.B b"), "     ab\n");
}

#[test]
fn lines_that_are_not_filled() {
    let text = "a\n.EX\nb  c\n\td\te\n\n\nf\n.EE\ng\nh\n.br\ni\n.sp 3\nj\n.sp";
    let expected = "     a\n     b  c\n          d    e\n\n     f\n     g h\n     i\n\n     j\n";
    assert_eq!(set(text), expected);
    assert_eq!(set(".EX\n.B a b\n.I c\n.EE"), "     a b\n     c\n");
}

/// A paragraph and a heading end what the requests before them have set.
#[test]
fn what_was_set_is_reset() {
    assert_eq!(
        set(".TP 9\na\nb\n.PP\nc\n.TP\nd\ne"),
        "\n     a        b\n\n     c\n\n     d    e\n"
    );
    let distances = "a\n.PD 0\n.PP\nb\n.PD\n.PP\nc\n.PD 3\n.PP\nd";
    assert_eq!(set(distances), "     a\n     b\n\n     c\n\n     d\n");
    let open =
        ".RS 3\n.TP 9\na\n.RS\n.PD 0\n.nf\nb\n.TP\n.SH C\nd\ne\n.PP\nf\n.TP\ng\nh\n.RE\n.PP\ni";
    let expected = "\nC\n     d e\n\n     f\n\n     g    h\n\n     i\n";
    assert!(set(open).ends_with(expected), "{}", set(open));
    let inside = ".TP 9\na\nb\n.RS\nc\n.TP\nd\ne\n.RE\n.TP\nf\ng";
    let expected =
        "\n     a        b\n              c\n\n              d    e\n\n     f        g\n";
    assert_eq!(set(inside), expected);
    assert_eq!(set(".TP\n.PP\na\nb\n.TP\n.SH B\nc"), "\n     a b\n\nB\n     c\n");
    assert_eq!(set(".TP 9\na\nb\n.SH C\n.TP\nd\ne"), "\n     a        b\n\nC\n     d    e\n");
}

#[test]
fn what_only_the_setter_sees_is_not_printed() {
    assert_eq!(set("a\\ b\\0c\\c d\n.L x\\c\n"), "     a b c d `x'\n");
    assert_eq!(set(".nf\na  \nb\\c\nc"), "     a\n     bc\n");
    assert_eq!(format("\n\n.sp\na", 30), "     a\n");
    let full = "aaaa\\cb bbbbb ccccc ddddddd \\c eee";
    assert_eq!(format(full, 30), "     aaaab bbbbb ccccc ddddddd\n     eee\n");
    assert_eq!(set(".TP 9\n.B a\\cb\nc"), "\n     ab       c\n");
    assert_eq!(set(".IP \\c\n.SH \\c\na"), "\n     a\n");
}

#[test]
fn the_head() {
    assert_eq!(format(".TH A 2 more\nb", 20), "A(2)    more    A(2)\n     b\n");
    assert_eq!(format(".TH LONGTITLE 2 more\n", 10), "LONGTITLE(2) more LONGTITLE(2)\n");
}

#[test]
fn the_names_of_a_page() {
    let page = ".TH X 1\n.SH NAME\nx, y,\nz \\- do it \\- well\n.SH SYNOPSIS\n.B a, b \\- c";
    let expected = ["x", "y", "z"].map(String::from).to_vec();
    assert_eq!(names(page), (expected, "do it - well".into()));
    assert_eq!(names("nothing"), (vec![], "".into()));
}

#[test]
fn nothing_panics() {
    let parts = [
        ".TP",
        ".IP",
        ".RS",
        ".RE",
        ".HP",
        ".PP",
        ".SH",
        ".TF",
        ".PD",
        ".EX",
        ".EE",
        ".sp",
        ".br",
        ".TH",
        ".L",
        ".LR",
        ".B",
        "\n",
        "\n",
        "\n",
        " ",
        "\t",
        "\"",
        "\\",
        "\\c",
        "\\(",
        "\\f",
        "a",
        "é",
        "99999999999999999999",
        "7",
        "0",
        ".",
    ];
    let mut state = 1_u64;
    for _ in 0..if cfg!(miri) { 40 } else { 20_000 } {
        let mut page = String::new();
        for _ in 0..30 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            page += parts[(state >> 33) as usize % parts.len()];
            page += if state >> 63 == 0 { " " } else { "" };
        }
        format(&page, (state >> 40) as usize % 40);
        names(&page);
    }
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The sections and titles of r9's own pages, with their text.
fn pages() -> Vec<(String, String, String)> {
    let mut pages = Vec::new();
    for section in fs::read_dir(root().join("user/archive/lib/man")).expect("the manual") {
        let section = section.expect("a section");
        for page in fs::read_dir(section.path()).expect("a section") {
            let page = page.expect("a page");
            let text = fs::read_to_string(page.path()).expect("text");
            let name = |name: std::ffi::OsString| name.into_string().expect("a name");
            pages.push((name(section.file_name()), name(page.file_name()), text));
        }
    }
    pages
}

/// What is wrong with a page of ours.
fn faults(section: &str, title: &str, text: &str, all: &BTreeSet<(String, String)>) -> Vec<String> {
    let mut faults = Vec::new();
    let head = format!(".TH {} {section}", title.trim_start_matches('0').to_uppercase());
    if text.lines().next() != Some(&head) {
        faults.push(format!("the first line isn't {head}"));
    }
    let (names, about) = names(text);
    let is_named = names.iter().any(|name| name == title.trim_start_matches('0'));
    if !is_named || about.is_empty() || about.ends_with('.') {
        faults.push("the NAME section is wrong".into());
    }
    let mut setter = Setter::new(70);
    for (number, line) in text.lines().enumerate() {
        if !setter.line(line) || line.is_empty() || line.ends_with(' ') || !line.is_ascii() {
            faults.push(format!("line {}: {line}", number + 1));
        }
        let too_many = [(".LR ", 2), (".RL ", 3)].iter().any(|(request, most)| {
            line.strip_prefix(request).is_some_and(|rest| arguments(rest).len() > *most)
        });
        if too_many {
            faults.push(format!("line {}: too many words: {line}", number + 1));
        }
        let words = line.strip_prefix(".IR ").map(arguments).unwrap_or_default();
        let place = words.get(1).and_then(|word| word.strip_prefix('(')?.split_once(')'));
        if let Some((place, _)) = place
            && !all.contains(&(place.to_string(), words[0].to_lowercase()))
        {
            faults.push(format!("line {}: no page {}({place})", number + 1, words[0]));
        }
    }
    if !setter.outer.is_empty() {
        faults.push("an .RS without its .RE".into());
    }
    for line in format(text, 70).lines().filter(|line| line.chars().count() > 70) {
        faults.push(format!("too long: {line}"));
    }
    faults
}

#[test]
#[cfg_attr(miri, ignore = "reads files")]
fn our_pages_are_right() {
    let pages = pages();
    let all = pages
        .iter()
        .map(|(section, title, _)| (section.clone(), title.trim_start_matches('0').to_string()));
    let all: BTreeSet<_> = all.collect();
    let mut count = 0;
    for (section, title, text) in &pages {
        for fault in faults(section, title, text, &all) {
            eprintln!("{section}/{title}: {fault}");
            count += 1;
        }
    }
    assert_eq!(count, 0);
}

#[test]
#[cfg_attr(miri, ignore = "reads files")]
fn every_program_has_a_page() {
    let named: BTreeSet<_> = pages().iter().flat_map(|(_, _, text)| names(text).0).collect();
    let manifest = fs::read_to_string(root().join("user/Cargo.toml")).expect("the workspace");
    let members = manifest.split_once("members").expect("members").1;
    let members = members.split_once(']').expect("the end").0;
    let programs = members.split('"').skip(1).step_by(2).map(String::from);
    let scripts = fs::read_dir(root().join("user/archive/rc/bin")).expect("the scripts");
    let scripts =
        scripts.map(|entry| entry.expect("a script").file_name().into_string().expect("a name"));
    let no_programs = ["libr9", "libc", "chello", "selftest"];
    let missing: Vec<_> = programs
        .chain(scripts)
        .filter(|name| !named.contains(name) && !no_programs.contains(&name.as_str()))
        .collect();
    assert!(missing.is_empty(), "without a page: {missing:?}");
}
