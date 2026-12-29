//! What `Edit` does with windows and files in memory.

use super::*;
use edittext::Patterns;

use crate::edit::Host;
use crate::editor::{Piece, Side};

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
        ("|wc -l", "Edit: |wc -l: not yet\n"),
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
        let mut host = Host { session, files: disk, selected: vec![] };
        let source = b"X ,s/a/long text/g\n,x/c/ d\n/bat|text/ k\n,p";
        let done = crate::testalloc::with_allocations(fails, || {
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
