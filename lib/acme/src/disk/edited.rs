//! What `Edit` does with windows and files in memory.

use super::*;
use edittext::Patterns;

use crate::edit::Host;
use crate::editor::{Piece, Side};
use crate::testalloc::with_large_allocations;

impl User {
    /// Run `Edit` with an argument for a window, and return what is said in `/d`.
    fn edit_by(&mut self, id: WindowId, source: impl AsRef<[u8]>) -> String {
        let piece =
            |bytes: &[u8]| Piece { bytes: bytes.to_vec(), text: TextId::Tag(id), range: 0..0 };
        let (command, argument) = (piece(b"Edit "), piece(source.as_ref()));
        let done = self.session.edit(Some(id), &command, Some(&argument), "/d", &mut self.disk);
        self.session.report("/d", done);
        self.errors("/d")
    }

    fn dot(&self, id: WindowId) -> Range<usize> {
        self.session.editor.selection(TextId::Body(id)).unwrap()
    }
}

#[test]
fn a_command_in_a_tag_is_undone_by_one_undo() {
    let (mut user, id) = User::with_file("a cat\na bat\n");
    user.run(id, "Edit ,s/a/o/g");
    assert_eq!((user.body(id).as_str(), user.dot(id)), ("o cot\no bot\n", 0..12));
    user.run(id, "Edit ,x/o /  d");
    assert_eq!((user.body(id).as_str(), user.dot(id)), ("cot\nbot\n", 4..4));
    assert!(user.is_unsaved(id));
    user.run(id, "Undo");
    assert_eq!(user.body(id), "o cot\no bot\n");
    user.run(id, "Undo");
    assert_eq!(user.body(id), "a cat\na bat\n");
    assert!(!user.is_unsaved(id));
    user.run(id, "Redo");
    assert_eq!(user.body(id), "o cot\no bot\n");
    user.run(id, "Edit");
    assert_eq!((user.body(id).as_str(), user.errors("/d").as_str()), ("o cot\no bot\n", ""));
}

#[test]
fn commands_come_from_an_argument_too() {
    let (mut user, id) = User::with_file("one\ntwo\n");
    assert_eq!(user.edit_by(id, "2 i\nnew\nlines\n.\n1p\n"), "one\n");
    assert_eq!((user.body(id).as_str(), user.dot(id)), ("one\nnew\nlines\ntwo\n", 0..4));
    assert_eq!(user.edit_by(id, "/new/ =\n/new/ =#\n2p\n/l/p"), "/d/f:2\n/d/f:#4,#7\nnew\nl\n");
}

/// An error says where it is, and leaves the text, the selection, and what is tracked.
#[test]
fn an_error_changes_nothing() {
    let (mut user, id) = User::with_file("one two\n");
    let body = TextId::Body(id);
    user.session.editor.select(body, 4..7).unwrap();
    let track = user.session.editor.track(body, 0..3).unwrap();
    for (source, want) in [
        ("d\n/one/ c/x/\n/none/", "Edit: line 3: no match\n"),
        (",x/o/ m0", "Edit: the changes are not in order\n"),
        ("c/x/\n\nr none", "Edit: line 3: /d/none: file does not exist\n"),
        ("|", "Edit: command missing\n"),
        ("d\n|wc", "Edit: line 2: a program can only be run by itself\n"),
        ("/none/|wc", "Edit: no match\n"),
        ("q", "Edit: use Exit\n"),
        ("b none", "Edit: none: no such window\n"),
    ] {
        assert_eq!(user.edit_by(id, source), want, "{source}");
        assert_eq!((user.body(id).as_str(), user.dot(id)), ("one two\n", 4..7), "{source}");
        assert_eq!(user.session.editor.tracked(track), Ok(0..3), "{source}");
        assert!(!user.is_unsaved(id));
    }
    user.edit_by(id, "0a/> /\n,s/two/2/");
    assert_eq!(user.session.editor.tracked(track), Ok(2..5));
}

#[test]
fn windows_are_edited_and_written() {
    let files = [("/d/", ""), ("/d/a.c", "foo a\n"), ("/d/b.c", "foo b\n"), ("/d/c", "foo c\n")];
    let mut user = User::new(&files);
    let [a, b, c, dir] = ["a.c", "b.c", "c", "."].map(|name| {
        user.session.open(name, &mut user.disk);
        let want = format!("/d/{name}").replace("/.", "/").replace("//", "/");
        let ids: Vec<_> = user.session.editor.windows().collect();
        ids.into_iter().find(|&id| user.name(id) == want).unwrap()
    });
    user.session.editor.open(b"/d/+Errors", vec![], Side::Right).unwrap();
    assert_eq!(user.edit_by(c, "X/\\.c$/ ,s/foo/bar/"), "");
    assert_eq!([user.body(a), user.body(b), user.body(c)], ["bar a\n", "bar b\n", "foo c\n"]);
    assert_eq!((user.dot(a), user.dot(c)), (0..6, 0..0));
    let mut menu = vec!["'+  /d/a.c", "'+  /d/b.c", " +. /d/c"];
    let said = user.edit_by(c, "n");
    let mut said: Vec<_> = said.lines().collect();
    said.sort();
    menu.sort();
    assert_eq!(said, menu);
    assert_eq!(user.edit_by(c, "X/'/ w"), "");
    assert_eq!([user.disk.said("/d/a.c"), user.disk.said("/d/b.c")], ["bar a\n", "bar b\n"]);
    assert!(!user.is_unsaved(a) && !user.is_unsaved(b));
    user.edit_by(a, "X $a/x/");
    assert!(!user.is_unsaved(dir) && user.is_unsaved(c));
    assert_eq!(user.edit_by(c, "D a.c"), "Edit: /d/a.c: changes are not saved\n");
    assert_eq!(user.edit_by(c, "D a.c"), "");
    assert_eq!(user.edit_by(b, "u\nD"), "");
    assert!(user.session.editor.name(a).is_err() && user.session.editor.name(b).is_err());
    assert_eq!(user.edit_by(c, "B a.c b.c\n,s/bar/x/"), "");
    let a = user.holder("/d/a.c");
    assert_eq!((user.names().len(), user.body(a).as_str()), (4, "x a\n"));
}

#[test]
fn files_are_read_and_written() {
    let files = [("/d/f", "one\ntwo\n"), ("/d/g", "new\n"), ("/d/h", "old")];
    let mut user = User::new(&files);
    let id = user.open("f");
    assert_eq!(user.edit_by(id, "1r g"), "");
    assert_eq!((user.body(id).as_str(), user.dot(id)), ("new\ntwo\n", 0..4));
    let own = "Edit: /d/f: only the whole text can be written to its own file\n";
    assert_eq!([user.edit_by(id, "1w"), user.edit_by(id, "1w ../d/f")], [own, own]);
    assert_eq!(user.edit_by(id, "2w part"), "");
    let there = "Edit: /d/h: not written, as there is such a file; Put again to do so\n";
    assert_eq!([user.edit_by(id, "2w h"), user.disk.said("/d/h")], [there, "old"]);
    assert_eq!(user.edit_by(id, "2w h"), "");
    assert_eq!([user.disk.said("/d/part"), user.disk.said("/d/h")], ["two\n", "two\n"]);
    assert_eq!(user.disk.said("/d/f"), "one\ntwo\n");
    assert_eq!(user.edit_by(id, "e g"), "Edit: /d/g: changes are not saved\n");
    assert_eq!((user.name(id).as_str(), user.body(id).as_str()), ("/d/f", "new\ntwo\n"));
    assert_eq!(user.edit_by(id, "e g\n$a/end/"), "");
    assert_eq!((user.name(id).as_str(), user.body(id).as_str()), ("/d/g", "new\nend"));
    assert_eq!(user.edit_by(id, "f k\nw"), " +. /d/k\n".replace(" +", "'+"));
    assert_eq!(
        (user.disk.said("/d/k"), user.disk.said("/d/g")),
        ("new\nend".into(), "new\n".into())
    );
    assert!(!user.is_unsaved(id));
}

#[test]
fn a_mark_stays_at_its_text() {
    let (mut user, id) = User::with_file("one two three\n");
    assert_eq!(user.edit_by(id, "/two/ k"), "");
    user.session.editor.change(TextId::Body(id), 0..0, b"zero ").unwrap();
    assert_eq!(user.edit_by(id, "'p\n0a/x/\n'p\n' s/w/W/"), "twotwo\n");
    assert_eq!(user.body(id), "xzero one tWo three\n");
    assert_eq!(user.edit_by(id, "'d\n/three/ k\n' p"), "three\n");
    assert_eq!(user.session.marks.len(), 1);
}

#[test]
fn what_is_printed_is_as_it_was() {
    let mut user = User::new(&[("/d/f", "")]);
    let id = user.open("f");
    user.disk.put("/d/bad", 0o644, b"a\xff\nb");
    user.edit_by(id, "r bad");
    let piece = |bytes: &[u8]| Piece { bytes: bytes.to_vec(), text: TextId::Tag(id), range: 0..0 };
    let done = user.session.edit(Some(id), &piece(b"Edit ,p"), None, "/d", &mut user.disk);
    assert!(done.is_ok());
    let errors = TextId::Body(user.holder("/d/+Errors"));
    assert_eq!(user.session.editor.bytes(errors, 0..9).unwrap(), b"a\xff\nb\n");
}

#[test]
fn what_cannot_be_undone_is_refused() {
    let old = "a\n".repeat(200);
    let (mut user, id) = User::with_file(&old);
    let source = format!(",x/a/ c/{}/", "b".repeat(60_000));
    for _ in 0..2 {
        assert_eq!(user.edit_by(id, &source), "Edit: too large to undo\n");
        assert!(user.body(id) == old && user.dot(id) == (0..0) && !user.is_unsaved(id));
    }
}

/// Wherever memory ends, all windows are as before, and the next command works.
#[test]
fn no_memory_changes_no_window() {
    for fails in 0.. {
        let mut user = User::new(&[("/d/f", "a cat\na bat\n"), ("/d/g", "a rat\n")]);
        let [f, g] = ["f", "g"].map(|name| user.open(name));
        user.session.editor.select(TextId::Body(f), 2..5).unwrap();
        let mut patterns = Patterns::default();
        let mut out = vec![];
        let User { session, disk, .. } = &mut user;
        let mut host = Host::new(session, disk);
        let source = b"X ,s/a/long text/g\n,x/c/ d\n/bat|text/ k\n,p";
        let done = with_allocations(fails, || {
            sam::run(source, &mut host, Some(f), &mut patterns, &mut out)
        });
        let Err(failure) = done else {
            assert!(fails > 10, "{fails}");
            assert_eq!(user.body(g), "long text rlong textt\n");
            return;
        };
        assert_eq!(failure.why.why, "out of memory");
        assert_eq!([user.body(f), user.body(g)], ["a cat\na bat\n", "a rat\n"]);
        assert_eq!((user.dot(f), user.dot(g)), (2..5, 0..0));
        assert!(!user.is_unsaved(f) && !user.is_unsaved(g));
        assert_eq!(user.edit_by(f, ",s/a/o/g"), "");
        assert_eq!(user.body(f), "o cot\no bot\n");
    }
}

/// Loops that read or write end, and what was read once isn't read again.
#[test]
fn files_in_a_loop_have_a_limit() {
    let text = "a\n".repeat(3000);
    let (mut user, id) = User::with_file(&text);
    user.disk.put("/d/z", 0o644, b"zz");
    assert_eq!(user.edit_by(id, ",x r z"), "");
    assert_eq!(user.body(id), "zz".repeat(3000));
    assert_eq!(user.disk.done, ["read /d/z"]);
    user.run(id, "Undo");
    for (source, want) in [(",x .w new", 400..=500), (",x w", 3..=500)] {
        user.disk.done.clear();
        assert_eq!(user.edit_by(id, source), "Edit: too much to read and write\n");
        let written = user.disk.done.iter().filter(|done| done.starts_with("create")).count();
        assert!(want.contains(&written), "{source} {written}");
    }
    assert_eq!(user.disk.said("/d/new"), "a\n");
}

#[test]
fn a_part_that_is_not_written_whole_is_told_of() {
    let mut user = User::new(&[("/d/f", "one\ntwo\nthree\n"), ("/d/g", "old\n")]);
    let id = user.open("f");
    user.edit_by(id, "2w g");
    user.disk.faults = vec![("write /d/g", "file system full"), ("write /d/new", "disk error")];
    let end = "the file is damaged, and the whole text is only in the window\n";
    let want = format!("Edit: line 2: /d/g: file system full; {end}");
    assert_eq!(user.edit_by(id, "1s/o/0/\n2w g\n1d"), want);
    assert_eq!((user.disk.said("/d/g"), user.body(id)), ("tw".into(), "0ne\ntwo\nthree\n".into()));
    assert_eq!(user.edit_by(id, "2w new"), format!("Edit: /d/new: disk error; {end}"));
    user.disk.faults = vec![("create /d/g", "permission denied")];
    assert_eq!(user.edit_by(id, "3w g"), "Edit: /d/g: permission denied\n");
    user.disk.faults = vec![("check /d/g", "permission denied")];
    user.disk.done.clear();
    assert_eq!(user.edit_by(id, "3w g"), "Edit: /d/g: permission denied\n");
    assert_eq!(user.disk.done, ["check /d/g"]);
    user.disk.faults.clear();
    assert_eq!(user.edit_by(id, "3w g"), "");
    assert_eq!(user.disk.said("/d/g"), "three\n");
}

#[test]
fn a_window_without_a_name_gets_that_of_its_file() {
    let mut user = User::new(&[("/d/g", "old\n")]);
    let id = user.session.editor.open(b"", b"one\ntwo\n".to_vec(), Side::Active).unwrap();
    assert_eq!(user.edit_by(id, "w"), "Edit: no file name\n");
    assert_eq!(user.edit_by(id, "1w part"), "");
    assert_eq!((user.disk.said("/d/part"), user.name(id)), ("one\n".into(), "".into()));
    let there = "Edit: /d/g: not written, as there is such a file; Put again to do so\n";
    assert_eq!((user.edit_by(id, "w g").as_str(), user.name(id).as_str()), (there, ""));
    assert_eq!((user.edit_by(id, "w g").as_str(), user.name(id).as_str()), ("", "/d/g"));
    assert_eq!(user.disk.said("/d/g"), "one\ntwo\n");
    assert!(!user.is_unsaved(id));
}

#[test]
fn what_only_prints_leaves_one_undo() {
    let (mut user, id) = User::with_file("one\n");
    assert_eq!(user.edit_by(id, "1s/o/0/\nf\nX\nn\n1s/n/N/"), "'+. /d/f\n".repeat(3));
    user.run(id, "Undo");
    assert_eq!((user.body(id).as_str(), user.is_unsaved(id)), ("one\n", false));
    user.edit_by(id, "1s/o/0/\nf\nX\n/none/");
    assert_eq!((user.body(id).as_str(), user.is_unsaved(id)), ("one\n", false));
    user.edit_by(id, "1s/o/0/\nf h\n1s/n/N/");
    user.run(id, "Undo");
    assert_eq!(user.body(id), "0ne\n");
}

#[test]
fn an_error_leaves_what_is_seen() {
    let text: String = (0..500).map(|n| format!("line {n}\n")).collect();
    let (mut user, id) = User::with_file(&text);
    let body = TextId::Body(id);
    user.session.editor.select(body, 3000..3004).unwrap();
    let origin =
        |user: &User| user.session.editor.desk.pane(TextId::Body(id)).unwrap().view().origin();
    let before = origin(&user);
    assert_ne!(before, 0);
    for (source, line) in [(",d\n/none/", 2), (",x/line/ c/a\\nb/\n1d\n/none/", 3)] {
        assert_eq!(user.edit_by(id, source), format!("Edit: line {line}: no match\n"));
        assert_eq!((origin(&user), user.dot(id)), (before, 3000..3004), "{source}");
    }
}

/// Wherever the memory for a text of a file ends, both the window and the files are whole.
#[test]
fn no_memory_for_a_file_is_an_error() {
    const LARGE: usize = 2000;
    let old = "old line\n".repeat(1000);
    let new = "a new line\n".repeat(1200);
    for (source, name, text) in [
        ("e g", "/d/g", new.clone()),
        ("r g", "/d/f", new.clone()),
        ("w h", "/d/f", old.clone()),
        ("2,$w h", "/d/f", old.clone()),
        ("s/old/new/\nw", "/d/f", old.replacen("old", "new", 1)),
    ] {
        for fails in 0.. {
            let mut user = User::new(&[("/d/f", &old), ("/d/g", &new)]);
            let id = user.open("f");
            user.session.editor.select(TextId::Body(id), 0..old.len()).unwrap();
            let mut patterns = Patterns::default();
            let mut out = vec![];
            let User { session, disk } = &mut user;
            let mut host = Host::new(session, disk);
            let done = with_large_allocations(fails, LARGE, || {
                sam::run(source.as_bytes(), &mut host, Some(id), &mut patterns, &mut out)
            });
            assert_eq!(user.disk.said("/d/g"), new);
            let Err(failure) = done else {
                assert!(user.name(id) == name && user.body(id) == text, "{source}");
                assert!(fails > 0 || source.contains('w'), "{source}");
                break;
            };
            assert_eq!(failure.why.why, "out of memory");
            assert!(user.name(id) == "/d/f" && user.body(id) == old, "{source} {fails}");
            assert!(user.dot(id) == (0..old.len()) && !user.is_unsaved(id), "{source} {fails}");
            assert_eq!(user.disk.said("/d/f"), old);
            assert_eq!(user.edit_by(id, source), "", "{source} {fails}");
            assert!(user.name(id) == name && user.body(id) == text, "{source} {fails}");
        }
    }
}

/// A name that can't be used is not said whole.
#[test]
fn a_long_name_is_an_error() {
    let (mut user, id) = User::with_file("one\n");
    for bytes in [&b"a"[..], b"\xff", b"/a"] {
        for command in ["b", "B", "D", "e", "f", "r", "w"] {
            let source = [command.as_bytes(), b" ", &bytes.repeat(10_000)].concat();
            let said = user.edit_by(id, &source);
            assert!((10..1000).contains(&said.len()), "{command} {}", said.len());
            assert_eq!((user.name(id).as_str(), user.body(id).as_str()), ("/d/f", "one\n"));
        }
    }
}

/// Without memory for the new name the window keeps the old text with the old name.
#[test]
fn no_memory_for_a_name_is_an_error() {
    let long = format!("/d/{}", "g".repeat(180));
    for fails in 0.. {
        let mut user = User::new(&[("/d/f", "old\n"), (&long, "new\n")]);
        let id = user.open("f");
        let mut patterns = Patterns::default();
        let mut out = vec![];
        let User { session, disk } = &mut user;
        let mut host = Host::new(session, disk);
        let source = format!("e {long}");
        let done = with_large_allocations(fails, 200, || {
            sam::run(source.as_bytes(), &mut host, Some(id), &mut patterns, &mut out)
        });
        if done.is_ok() {
            assert!(fails > 1);
            assert_eq!((user.name(id), user.body(id)), (long, "new\n".into()));
            return;
        }
        assert_eq!((user.name(id).as_str(), user.body(id).as_str()), ("/d/f", "old\n"), "{fails}");
        assert!(!user.is_unsaved(id));
    }
}

/// Slow files end a loop too, and the first is always written.
#[test]
fn files_have_a_limit_of_time() {
    for (pace, source, want) in [(100, ",x .w new", 8..=30), (9000, ",x .w new", 1..=1)] {
        let (mut user, id) = User::with_file(&"a\n".repeat(100));
        user.disk.pace = pace;
        assert_eq!(user.edit_by(id, source), "Edit: too much to read and write\n");
        let written = user.disk.done.iter().filter(|done| done.starts_with("create")).count();
        assert!(want.contains(&written), "{pace} {written}");
        assert_eq!(user.edit_by(id, "1w new"), "");
    }
    let mut user = User::new(&[("/d/f", "f"), ("/d/g", "g"), ("/d/h", "h")]);
    let id = user.open("f");
    user.disk.pace = 3000;
    assert_eq!(user.edit_by(id, "B g h"), "Edit: too much to read and write\n");
    assert_eq!(user.names().len(), 2);
}

/// A text that is too large to undo and a name are taken together or not at all.
#[test]
fn a_large_text_and_its_name_come_together() {
    let long = format!("/d/{}", "g".repeat(180));
    let large = "line\n".repeat(2 << 20);
    for fails in 0.. {
        let mut user = User::new(&[("/d/f", "old\n"), (&long, &large)]);
        let id = user.open("f");
        let tag = user.text(TextId::Tag(id));
        let source = format!("e {long}");
        let said = format!("Edit: {long}: too large to undo, do it again to have it done\n");
        assert_eq!(user.edit_by(id, &source), said);
        assert_eq!((user.text(TextId::Tag(id)), user.body(id)), (tag, "old\n".into()));
        let mut patterns = Patterns::default();
        let mut out = vec![];
        let User { session, disk } = &mut user;
        let mut host = Host::new(session, disk);
        let done = with_large_allocations(fails, 200, || {
            sam::run(source.as_bytes(), &mut host, Some(id), &mut patterns, &mut out)
        });
        let is_new = user.body(id) == large;
        assert_eq!((done.is_ok(), user.name(id) == long), (is_new, is_new), "{fails}");
        assert!(is_new || user.body(id) == "old\n" && user.name(id) == "/d/f", "{fails}");
        if is_new {
            assert!(fails > 1);
            return;
        }
    }
}
