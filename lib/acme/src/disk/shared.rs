//! What the commands do when two windows have one text.

use super::*;
use crate::edit::Host;
use crate::testalloc::{with_allocations, with_large_allocations};
use sam::{FileCommand, Windows};

impl User {
    /// Open a second window with `Zerox` in the tag.
    fn zerox(&mut self, id: WindowId) -> WindowId {
        self.run(id, "Zerox");
        self.newest()
    }

    fn newest(&self) -> WindowId {
        self.session.editor.windows().max_by_key(|id| id.0).unwrap()
    }

    fn count(&self) -> usize {
        self.session.editor.windows().count()
    }
}

#[test]
fn zerox_is_for_the_window_or_the_one_named() {
    let (mut user, f) = User::with_file("one\n");
    user.disk.put("/d/g", 0o644, b"two\n");
    user.disk.put("/d/", 0o755, b"");
    user.session.open("g", &mut user.disk);
    let g = user.newest();
    let two = user.zerox(f);
    assert_eq!((user.name(two).as_str(), user.body(two).as_str()), ("/d/f", "one\n"));
    user.run(f, "Zerox g f");
    let bodies = [WindowId(two.0 + 1), WindowId(two.0 + 2)].map(|id| user.body(id));
    assert_eq!(bodies, ["two\n", "one\n"]);
    user.run(f, "Zerox none");
    assert_eq!((user.errors("/d").as_str(), user.count()), ("/d/none: no such window\n", 5));
    user.session.open(".", &mut user.disk);
    let dir = user.newest();
    let other = user.zerox(dir);
    assert_eq!((user.name(other).as_str(), user.is_unsaved(other)), ("/d/", false));
    user.edit(g, "2\n");
    assert_eq!(user.body(WindowId(two.0 + 1)), "2\n");
}

/// Of a sweep with button 1 added, the window is the one with the selection.
#[test]
fn zerox_with_an_argument_is_for_the_window_of_that() {
    let (mut user, f) = User::with_file("one\n");
    user.disk.put("/d/g", 0o644, b"two\n");
    user.session.open("g", &mut user.disk);
    let g = user.newest();
    user.sweep(TextId::Body(g), 1);
    let tag = TextId::Tag(f);
    let len = user.text(tag).len();
    user.session.editor.change(tag, len..len, b"Zerox").unwrap();
    let (x, y) = user.session.editor.spot(tag, len + 1).unwrap().unwrap();
    for buttons in [0, 2, 3, 2, 0] {
        user.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut user.disk);
    }
    let new = user.newest();
    assert_eq!((user.count(), user.body(new).as_str()), (3, "two\n"));
}

/// What one window has written the other may write over, also when the first is closed.
#[test]
fn a_file_is_known_to_all_windows() {
    let (mut user, one) = User::with_file("old\n");
    let two = user.zerox(one);
    user.edit(one, "new\n");
    user.run(two, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("new\n", ""));
    assert!(!user.is_unsaved(one));
    user.edit(two, "newer\n");
    user.run(one, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("newer\n", ""));
    user.run(one, "Del");
    user.edit(two, "newest\n");
    user.run(two, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("newest\n", ""));
    user.disk.put("/d/f", 0o644, b"another\n");
    let one = user.zerox(two);
    user.run(one, "Get");
    assert_eq!((user.body(two).as_str(), user.count()), ("another\n", 2));
}

/// `Exit` and `Putall` have to do with a text once, though it has two windows.
#[test]
fn a_text_is_named_and_written_once() {
    let (mut user, one) = User::with_file("old\n");
    user.zerox(one);
    user.edit(one, "new\n");
    assert!(!user.run(one, "Exit"));
    assert_eq!(user.errors("/d"), "/d/f: changes are not saved\n");
    assert!(user.run(one, "Exit"));
    user.disk.put("/d/f", 0o644, b"theirs\n");
    user.run(one, "Putall");
    assert_eq!(user.errors("/d").lines().count(), 1);
    assert_eq!(user.disk.said("/d/f"), "theirs\n");
    user.run(one, "Putall");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("new\n", ""));
}

/// One that somebody changed, one that can't be written and one that can't be found out about
/// don't keep the others from being saved.
#[test]
fn putall_goes_on_after_one_that_fails() {
    let mut user = User::new(&[("/d/a", "a\n"), ("/d/b", "b\n"), ("/d/c", "c\n"), ("/d/e", "e\n")]);
    let ids = ["a", "b", "c", "e"].map(|name| {
        user.session.open(name, &mut user.disk);
        user.newest()
    });
    ids.iter().for_each(|&id| user.edit(id, "text\n"));
    user.disk.put("/d/a", 0o644, b"theirs\n");
    user.disk.faults = vec![("check /d/b", "permission denied"), ("stat /d/c", "disk error")];
    user.run(ids[0], "Putall");
    assert_eq!(ids.map(|id| user.is_unsaved(id)), [true, true, true, false]);
    let said = user.errors("/d");
    let mut said: Vec<_> = said.lines().map(|line| line.split_once(": ").unwrap()).collect();
    said.sort_unstable();
    assert_eq!(said.iter().map(|(path, _)| *path).collect::<Vec<_>>(), ["/d/a", "/d/b", "/d/c"]);
    assert_eq!((said[1].1, said[2].1), ("permission denied", "disk error"));
    user.disk.faults.clear();
    user.run(ids[3], "Putall");
    assert_eq!(ids.map(|id| user.is_unsaved(id)), [false; 4]);
    assert_eq!((user.disk.said("/d/a").as_str(), user.errors("/d").as_str()), ("text\n", ""));
}

/// `Edit` has each text once, as the window that it was run for, and closes all windows of it.
#[test]
fn edit_has_each_text_once() {
    let (mut user, one) = User::with_file("a cat\n");
    let two = user.zerox(one);
    user.session.editor.select(TextId::Body(one), 0..1).unwrap();
    user.session.editor.select(TextId::Body(two), 0..0).unwrap();
    user.run(two, "Edit X/f/ ,s/a/oo/g");
    assert_eq!((user.body(one).as_str(), user.errors("/d").as_str()), ("oo coot\n", ""));
    let selected = |user: &User, id| user.session.editor.selection(TextId::Body(id)).unwrap();
    assert_eq!(selected(&user, two), 0..8);
    assert!(selected(&user, one).len() < 8);
    user.run(two, "Undo");
    assert_eq!(user.body(one), "a cat\n");
    user.run(two, "Edit n");
    assert_eq!(user.errors("/d").lines().count(), 1);
    user.run(one, "Edit /cat/k");
    user.run(two, "Edit 'd");
    assert_eq!((user.body(one).as_str(), user.errors("/d").as_str()), ("a \n", ""));
    user.run(two, "Edit D");
    assert_eq!(user.errors("/d"), "Edit: /d/f: changes are not saved\n");
    user.run(two, "Edit D");
    assert_eq!(user.count(), 0);
}

/// A mark that was set in a window is there for the other when the first is closed.
#[test]
fn a_mark_outlives_the_window() {
    let (mut user, one) = User::with_file("a cat\n");
    let two = user.zerox(one);
    user.run(one, "Edit /cat/k");
    user.run(one, "Del");
    user.run(two, "Edit 'c/dog/");
    assert_eq!((user.body(two).as_str(), user.errors("/d").as_str()), ("a dog\n", ""));
}

#[test]
fn a_file_is_shown_in_the_window_that_was_used_last() {
    let (mut user, one) = User::with_file("f\n");
    let two = user.zerox(one);
    for id in [two, one] {
        user.sweep(TextId::Body(id), 1);
        assert_eq!(user.session.holder("/d/f"), Some(id));
    }
    user.session.open("f", &mut user.disk);
    assert_eq!(user.count(), 2);
}

/// A file that `Edit e` has no memory for leaves the names of both windows, and so does a name.
#[test]
fn want_of_memory_leaves_both_names() {
    let long = std::format!("/d/{}", "n".repeat(200));
    let large = "new\n".repeat(20_000);
    for text in [&large, "old\n"] {
        let mut is_done = false;
        for fails in 0..200 {
            let mut user = User::new(&[("/d/f", "old\n"), (&long, &large)]);
            let one = user.open("f");
            let two = user.zerox(one);
            user.session.editor.select(TextId::Tag(two), 1..3).unwrap();
            let User { session, disk } = &mut user;
            is_done = if text == large {
                let mut host = Host::new(session, disk);
                with_large_allocations(fails, 4096, || {
                    host.file(Some(one), FileCommand::Load, long.as_bytes()).is_ok()
                })
            } else {
                with_allocations(fails, || session.editor.set_name(one, long.as_bytes()).is_ok())
            };
            user.session.editor.settle().unwrap();
            let want = if is_done { (long.as_str(), text) } else { ("/d/f", "old\n") };
            for id in [one, two] {
                assert_eq!(user.name(id), want.0, "{fails}");
                assert!(user.body(id) == want.1, "{fails}");
            }
            let selected = user.session.editor.selection(TextId::Tag(two)).unwrap();
            assert!(is_done || selected == (1..3), "{fails} {selected:?}");
            if is_done {
                assert!(fails > 0);
                break;
            }
        }
        assert!(is_done);
    }
}

/// The mark is that of the text after an `Edit` that fails, whichever window it was run for.
#[test]
fn an_edit_that_fails_leaves_the_mark_and_both_selections() {
    let (mut user, one) = User::with_file("a cat, a bat\n");
    let two = user.zerox(one);
    user.run(one, "Edit /bat/k");
    user.session.editor.select(TextId::Body(one), 2..5).unwrap();
    user.session.editor.select(TextId::Body(two), 9..12).unwrap();
    user.run(two, "Edit {\n,s/a/ooo/g\n}\n/none/");
    let said = user.errors("/d");
    assert!(said.contains("no match"), "{said}");
    let selected = [one, two].map(|id| user.session.editor.selection(TextId::Body(id)).unwrap());
    assert_eq!((user.body(one).as_str(), selected), ("a cat, a bat\n", [2..5, 9..12]));
    user.run(two, "Edit 'c/dog/");
    assert_eq!((user.body(one).as_str(), user.errors("/d").as_str()), ("a cat, a dog\n", ""));
}
