//! What `Dump` writes, and what `Load` makes of it.

use super::*;
use crate::testalloc::with_large_allocations;

const LARGE: usize = 1 << 12;

impl User {
    /// The names, the texts, and which of them aren't saved, in the order of the screen.
    fn state(&mut self) -> Vec<(String, String, bool)> {
        let ids: Vec<_> = self.session.editor.windows().collect();
        let state = |id| (self.name(id), self.body(id), self.is_unsaved(id));
        ids.into_iter().map(state).collect()
    }

    fn first(&self) -> WindowId {
        self.session.editor.windows().next().unwrap()
    }

    /// Run a command of the tag at the top.
    fn run_at_top(&mut self, command: &str) -> bool {
        let len = self.text(TextId::Screen).len();
        self.session.editor.change(TextId::Screen, len..len, command.as_bytes()).unwrap();
        let is_end = self.sweep_word(TextId::Screen, command);
        let len = self.text(TextId::Screen).len();
        if self.text(TextId::Screen).ends_with(command) {
            let start = len - command.len();
            self.session.editor.change(TextId::Screen, start..len, b"").unwrap();
        }
        is_end
    }
}

/// `/d/f` with changes in two windows, and `/d/g` without.
fn changed() -> User {
    let mut user = User::new(&[("/d/f", "old\n"), ("/d/g", "clean\n")]);
    let id = user.open("f");
    user.session.open("g", &mut user.disk);
    user.edit(id, "new\n");
    user.run(id, "Zerox");
    user.disk.done.clear();
    user
}

/// The text of a file that has no changes is read again, and the changes come out of the dump.
#[test]
fn what_was_dumped_comes_back() {
    let mut user = changed();
    let before = user.state();
    user.run_at_top("Dump");
    assert_eq!(user.errors("/d"), "");
    assert_eq!(user.disk.files["/d/acme.dump"].mode & 0o777, 0o600);
    assert_eq!(user.disk.said("/d/f"), "old\n");
    assert!(
        user.is_unsaved(
            before
                .iter()
                .position(|held| held.2)
                .map(|at| { user.session.editor.windows().nth(at).unwrap() })
                .unwrap()
        )
    );

    let mut other = User::new(&[]);
    std::mem::swap(&mut other.disk, &mut user.disk);
    other.session.restore("acme.dump", &mut other.disk);
    assert_eq!((other.state(), other.errors("/d").as_str()), (before.clone(), ""));
    let twins = other.session.editor.texts().count();
    assert_eq!((twins, other.session.editor.windows().count()), (2, 3));

    other.disk.put("/d/g", 0o644, b"by now\n");
    other.run_at_top("Load");
    assert_eq!(other.errors("/d"), "/d/f: changes are not saved\n");
    other.run_at_top("Load");
    let clean = other.state().into_iter().find(|held| held.0 == "/d/g").unwrap();
    assert_eq!((clean.1.as_str(), clean.2), ("by now\n", false));
}

/// Nothing says that the file is as it was when the text was changed, so the first `Put` asks.
#[test]
fn put_asks_after_a_load() {
    let mut user = changed();
    user.run_at_top("Dump x");
    user.disk.put("/d/f", 0o644, b"theirs\n");
    let mut other = User::new(&[]);
    std::mem::swap(&mut other.disk, &mut user.disk);
    other.session.restore("/d/x", &mut other.disk);
    let ids: Vec<_> = other.session.editor.windows().collect();
    let f = ids.into_iter().find(|&id| other.name(id) == "/d/f").unwrap();
    other.run(f, "Put");
    assert_eq!(other.disk.said("/d/f"), "theirs\n");
    assert_eq!(other.errors("/d").lines().count(), 1);
    other.run(f, "Put");
    assert_eq!((other.disk.said("/d/f").as_str(), other.errors("/d").as_str()), ("new\n", ""));
}

/// `Load` names what would be lost and changes nothing, until it is asked for again.
#[test]
fn load_asks_before_changes_are_lost() {
    let mut user = User::new(&[("/d/f", "old\n")]);
    let id = user.open("f");
    user.run_at_top("Dump");
    user.edit(id, "new\n");
    user.run_at_top("Load");
    assert_eq!(
        (user.body(id).as_str(), user.errors("/d").as_str()),
        ("new\n", "/d/f: changes are not saved\n")
    );
    user.edit(id, "newer\n");
    user.run_at_top("Load");
    assert_eq!(
        (user.body(id).as_str(), user.errors("/d").as_str()),
        ("newer\n", "/d/f: changes are not saved\n")
    );
    user.run_at_top("Load");
    assert!(user.session.editor.name(id).is_err());
    let id = user.first();
    assert_eq!((user.body(id).as_str(), user.errors("/d").as_str()), ("old\n", ""));
}

#[test]
fn what_is_no_dump_changes_nothing() {
    let mut user = changed();
    let before = user.state();
    user.run_at_top("Dump");
    let whole = user.disk.said("/d/acme.dump");
    for (text, want) in [
        ("some text\n", "/d/x: is damaged, or no dump\n"),
        ("", "/d/x: is damaged, or no dump\n"),
        (&whole[..whole.len() - 1], "/d/x: is damaged, or no dump\n"),
    ] {
        user.disk.put("/d/x", 0o644, text.as_bytes());
        user.run_at_top("Load x");
        assert_eq!((user.errors("/d").as_str(), user.state()), (want, before.clone()));
    }
    user.run_at_top("Load none");
    assert_eq!(user.errors("/d"), "/d/none: file does not exist\n");
    assert_eq!(user.state(), before);
}

/// A dump takes the place of an older one, but not of anything else.
#[test]
fn dump_writes_only_over_a_dump() {
    let mut user = changed();
    user.run_at_top("Dump g");
    assert_eq!(user.errors("/d"), "/d/g: not written, as the file there is no dump\n");
    assert_eq!(user.disk.said("/d/g"), "clean\n");
    user.disk.put("/d/s/", 0o755, b"");
    user.run_at_top("Dump s");
    assert_eq!(user.errors("/d"), "/d/s: is a directory\n");
    user.disk.put("/d/empty", 0o644, b"");
    for _ in 0..2 {
        user.run_at_top("Dump empty");
        assert_eq!(user.errors("/d"), "");
    }
    assert!(user.disk.said("/d/empty").starts_with("acme dump 1\n"));
    assert!(user.disk.files.keys().all(|path| !path.contains('~')));
}

/// Whichever step fails, a whole dump is there: the old or the new, or the new one beside it.
#[test]
fn a_dump_that_fails_leaves_one() {
    for at in 1.. {
        let mut user = changed();
        user.run_at_top("Dump");
        let old = user.disk.said("/d/acme.dump");
        let id = user.first();
        user.session.editor.change(TextId::Body(id), 0..0, b"more ").unwrap();
        user.disk.steps = 0;
        user.disk.trouble = Some(Trouble { at, why: "disk error", is_lasting: true });
        user.run_at_top("Dump");
        user.disk.trouble = None;
        let is_failed = user.disk.steps >= at;
        let is_whole =
            |bytes: &[u8]| bytes == old.as_bytes() || crate::dump::Dump::parse(bytes).is_ok();
        let mut files = user.disk.files.iter().filter(|(path, _)| path.contains("acme.dump"));
        assert!(files.any(|(_, file)| is_whole(&file.bytes)), "{at}");
        if !is_failed {
            assert!(at > 5 && user.disk.said("/d/acme.dump") != old);
            return;
        }
    }
}

#[test]
fn the_dump_is_at_home() {
    let mut user = changed();
    user.session.set_home("/h".into());
    let id = user.first();
    user.run(id, "Dump");
    assert!(user.disk.files.contains_key("/h/acme.dump"));
    user.run_at_top("Exit");
    user.errors("/d");
    user.run(id, "Load");
    assert_eq!((user.errors("/d").as_str(), user.session.editor.windows().count()), ("", 3));
    assert!(user.session.editor.name(id).is_err());
}

/// What isn't there any more is said, and the rest comes back.
#[test]
fn a_file_that_is_gone_is_said() {
    let mut user = changed();
    user.run_at_top("Dump");
    user.disk.files.remove("/d/g");
    user.run_at_top("Exit");
    user.errors("/d");
    user.run_at_top("Load");
    assert_eq!(user.errors("/d"), "/d/g: file does not exist\n");
    let mut state = user.state();
    state.sort();
    let want = [("/d/f", "new\n", true), ("/d/f", "new\n", true), ("/d/g", "", false)];
    assert_eq!(state, want.map(|(name, text, is)| (name.into(), text.into(), is)));
}

/// Without memory for large pieces a dump is whole or none, and a load is one or changes nothing.
#[test]
fn want_of_memory_loses_nothing() {
    let text = "a line of a text\n".repeat(3000);
    let commands = [("Dump", false), ("Load", true)];
    for (command, is_load) in commands {
        for fails in 0.. {
            let mut user = changed();
            let id = user.first();
            user.edit(id, &text);
            let before = user.state();
            if is_load {
                user.run_at_top("Dump");
                user.run_at_top("Exit");
                user.errors("/d");
            }
            let User { session, disk } = &mut user;
            with_large_allocations(fails, LARGE, || {
                let result = match is_load {
                    true => session.load_dump("/d", None, disk),
                    false => session.dump("/d", None, disk),
                };
                session.report("/d", result);
            });
            let said = user.errors("/d");
            assert_eq!(user.state(), before, "{command} {fails}");
            let is_same = user.session.editor.name(id).is_ok();
            if said.is_empty() {
                assert!(is_same != is_load && fails > 1, "{command} {fails}");
                assert!(user.disk.files.contains_key("/d/acme.dump"));
                break;
            }
            assert!(said.contains("out of memory"), "{said}");
            assert!(is_same && user.disk.files.contains_key("/d/acme.dump") == is_load);
        }
    }
}
