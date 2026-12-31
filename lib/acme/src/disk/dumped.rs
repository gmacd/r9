//! What `Dump` writes, and what `Load` makes of it.

use super::*;
use crate::commands::Action;
use crate::editor::Side;
use crate::report::Report;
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

/// Output that found no place is in no file, so that a dump has it.
#[test]
fn output_without_a_place_comes_back() {
    let (mut user, id) = User::with_file("b\na\n");
    user.sweep(TextId::Body(id), 1);
    user.run(id, "|sort");
    let Some(Action::Start { id: command, .. }) = user.session.next_action() else { panic!() };
    user.session.editor.change(TextId::Body(id), 1..1, b"typed").unwrap();
    for report in [Report::Output(b"precious\n"), Report::Ended(""), Report::Gone] {
        user.session.take_report(command, report);
    }
    user.errors("/d");
    let before = user.state();
    assert!(before.iter().any(|(name, text, _)| name == "/d/+Output" && text == "precious\n"));
    user.run_at_top("Dump");
    user.run_at_top("Load");
    user.errors("/d");
    user.run_at_top("Load");
    assert_eq!((user.state(), user.errors("/d").as_str()), (before, ""));
}

/// What was changed is so after a `Load` too, when it gets the name of a file.
#[test]
fn a_changed_text_without_a_file_stays_changed() {
    for name in ["/d/+Errors", "/d/"] {
        let mut user = User::new(&[("/d/a", "x"), ("/d/", "")]);
        user.open("a");
        if name == "/d/" {
            user.session.open(".", &mut user.disk);
        } else {
            user.session.editor.open(name.as_bytes(), vec![], Side::Right).unwrap();
        }
        let find = |user: &mut User| {
            let ids: Vec<_> = user.session.editor.windows().collect();
            ids.into_iter().find(|&id| user.name(id) == name).unwrap()
        };
        let id = find(&mut user);
        user.session.editor.change(TextId::Body(id), 0..0, b"my notes ").unwrap();
        let text = user.body(id);
        user.run_at_top("Dump");
        user.run_at_top("Load");
        let id = find(&mut user);
        assert_eq!(user.body(id), text);
        assert!(!user.is_unsaved(id));
        user.session.editor.set_name(id, b"/d/notes").unwrap();
        assert!(user.is_unsaved(id));
        user.run(id, "Del");
        assert_eq!(user.name(id), "/d/notes");
    }
}

/// A `Load` that fails has not told of changes that `Exit` would lose.
#[test]
fn a_load_that_fails_leaves_the_question() {
    let mut user = User::new(&[("/d/f", "old\n")]);
    let id = user.open("f");
    user.edit(id, &"a line\n".repeat(3000));
    user.run_at_top("Dump");
    user.run_at_top("Load");
    let User { session, disk } = &mut user;
    with_large_allocations(1, LARGE, || {
        let result = session.load_dump("/d", None, disk);
        session.report("/d", result);
    });
    assert!(user.errors("/d").contains("out of memory"));
    assert!(!user.run_at_top("Exit"));
    assert_eq!(user.errors("/d"), "/d/f: changes are not saved\n");
    assert!(user.run_at_top("Exit"));
}

#[test]
fn a_device_is_never_dumped_to() {
    let mut user = changed();
    user.disk.put("/dev/ctl", 0o644, b"");
    user.disk.device = Some(b'c');
    user.run_at_top("Dump /dev/ctl");
    let said = user.errors("/d");
    assert!(said.starts_with("/dev/ctl: is a device"), "{said}");
    assert!(!user.disk.done.iter().any(|done| done.starts_with("create")));
}

/// The state is written when the program ends unasked, but only if a text isn't saved, and to a new
/// file each time.  Times say nothing, as a machine without a clock starts at 0 each time.
#[test]
fn what_is_not_saved_is_rescued() {
    let (mut user, id) = User::with_file("old\n");
    assert_eq!(user.session.rescue(&mut user.disk), Ok(None));
    assert!(user.disk.done.is_empty());
    user.disk.clock = 10_000;
    let dumps = [(9, ".1.9"), (10, ".2.10"), (0, ""), (3, ".4.3"), (9, ".5.9")];
    for (pid, end) in dumps {
        user.disk.pid = pid;
        user.disk.clock -= 1000;
        let path = format!("/d/acme.dump{end}");
        user.edit(id, &path);
        if end.is_empty() {
            user.run_at_top("Dump");
            assert!(user.disk.said(&path).starts_with("acme dump 1\nnumber 3\nin 2\n"));
            continue;
        }
        user.disk.done.clear();
        let said = user.session.rescue(&mut user.disk).unwrap().unwrap();
        assert_eq!(said, format!("what isn't saved is in {path}"));
        let is_change =
            |done: &&String| !["read", "list"].iter().any(|word| done.starts_with(word));
        let done: Vec<_> = user.disk.done.iter().filter(is_change).collect();
        assert_eq!(done, [&format!("create {path}"), &format!("write {path}")]);
    }
    for (pid, end) in dumps {
        let path = format!("/d/acme.dump{end}");
        assert!(user.disk.said(&path).contains(&format!("{path}\n")), "{pid}");
    }
    let mut last = ["/d/acme.dump.5.9", "/d/acme.dump.4.3", "/d/acme.dump", "/d/acme.dump.2.10"]
        .into_iter()
        .peekable();
    while let Some(path) = last.next() {
        let (text, said) = restored(&mut user.disk);
        assert_eq!(text, path);
        assert!(said.ends_with(&format!("\n{path}: loaded\n")), "{said}");
        let first = format!("first:\n{}\n", last.peek().unwrap_or(&"/d/acme.dump.1.9"));
        assert!(said.contains(&first), "{said}");
        user.disk.files.remove(path);
    }
    assert_eq!(restored(&mut user.disk).1, "/d/acme.dump.1.9: loaded\n");
}

/// The text of the first window, and what is said, after a start with the newest dump.
fn restored(disk: &mut Disk) -> (String, String) {
    let mut user = User::new(&[]);
    std::mem::swap(&mut user.disk, disk);
    user.session.restore_newest(&mut user.disk);
    let said = user.errors("/d");
    std::mem::swap(&mut user.disk, disk);
    (user.state().first().map_or_else(String::new, |(_, text, _)| text.clone()), said)
}

/// A dump of a text, which is in the window `+Errors` too, whose start is seen.
fn numbered(number: &str, text: &str) -> Vec<u8> {
    let mut user = changed();
    let id = user.session.editor.windows().next().unwrap();
    user.edit(id, text);
    user.session.say("/d", &"a line\n".repeat(500));
    let errors = user.session.editor.windows().last().unwrap();
    user.session.editor.show(TextId::Body(errors), 0).unwrap();
    user.run_at_top("Dump");
    user.disk.said("/d/acme.dump").replace("number 1\n", number).into_bytes()
}

/// What was loaded is said last and seen, though the dump has a window for messages.  Damaged ones
/// are passed over and named, others with the same number too, and only some of many.
#[test]
fn what_was_loaded_is_said_last() {
    let mut disk = Disk::default();
    let whole = numbered("", "text");
    for number in 1..=15 {
        disk.put(&format!("/d/acme.dump.{number}.7"), 0o600, &whole);
    }
    disk.put("/d/acme.dump.15.8", 0o600, &whole);
    disk.put("/d/acme.dump.16.8", 0o600, &whole[..whole.len() / 2]);
    for name in
        ["acme.dump.x", "acme.dump.99", "acme.dump.99.x", "acme.dump.18446744073709551615.1"]
    {
        disk.put(&format!("/d/{name}"), 0o600, b"");
    }
    disk.put("/d/acme.dump", 0o600, &whole);
    let mut user = User::new(&[]);
    std::mem::swap(&mut user.disk, &mut disk);
    user.session.restore_newest(&mut user.disk);
    let ids: Vec<_> = user.session.editor.windows().collect();
    let id = ids.into_iter().find(|&id| user.name(id) == "/d/+Errors").unwrap();
    let text = user.body(id);
    let start = text.find("other dumps").unwrap();
    let others: String = (6..=14).rev().map(|n| format!("/d/acme.dump.{n}.7\n")).collect();
    let (before, after) = text[start..].split_once("/d/acme.dump.15.7\n").unwrap();
    assert_eq!(
        before,
        "other dumps, the newest first:\n/d/acme.dump.16.8: is damaged, or no dump\n"
    );
    let others = others.trim_end_matches("/d/acme.dump.6.7\n");
    assert_eq!(
        after,
        format!(
            "{others}and 7 more\n/d/acme.dump.15.8: loaded, and there is another with its number\n"
        )
    );
    let pane = user.session.editor.desk.pane(TextId::Body(id)).unwrap();
    assert!(pane.asked() > start - 7 * 500 / 2, "{} {start}", pane.asked());
}

/// A dump from before there were numbers is loaded, and comes after all others.
#[test]
fn a_dump_without_a_number_is_the_oldest() {
    let mut disk = Disk::default();
    disk.put("/d/acme.dump", 0o600, &numbered("", "own"));
    assert_eq!(restored(&mut disk).0, "own");
    disk.put("/d/acme.dump.1.7", 0o600, &numbered("", "other"));
    assert_eq!(restored(&mut disk).0, "other");
}

/// A new file that can't be removed is named.
#[test]
fn a_new_file_that_is_left_is_told_of() {
    for path in ["/d/f", "/d/acme.dump"] {
        let mut user = changed();
        let new = format!("{path}.~0.1");
        let faults = [("write", "file system full"), ("remove", "disk error")];
        user.disk.faults =
            faults.map(|(what, why)| (&*format!("{what} {new}").leak(), why)).to_vec();
        let id = user.session.editor.windows().next().unwrap();
        if path == "/d/f" {
            user.run(id, "Put")
        } else {
            user.run_at_top("Dump")
        };
        let said = user.errors("/d");
        assert!(said.contains(&format!("{path}: the new file {new} is left: disk error\n")));
        assert!(said.contains(&format!("{path}: file system full\n")), "{said}");
    }
}

#[test]
fn a_home_without_a_dump_is_told_of() {
    let mut user = User::new(&[("/d/a", "x")]);
    user.session.restore_newest(&mut user.disk);
    assert_eq!(user.errors("/d"), "/d: no dump to load\n");
}

/// The state is somewhere, and it is said where, when any one step fails.  It is in the home if a
/// note was all.  With memory for no copy of a text it is the same.
#[test]
fn a_rescue_does_what_it_can() {
    let text = "a line of a text\n".repeat(3000);
    let rescued = |at: usize, why: &'static str, fails: usize| {
        let (mut user, id) = User::with_file("old\n");
        user.session.set_home("/h".into());
        user.edit(id, &text);
        user.disk.steps = 0;
        user.disk.trouble = Some(Trouble { at, why, is_lasting: false });
        let User { session, disk } = &mut user;
        let said = with_large_allocations(fails, LARGE, || session.rescue(disk));
        let said = said.unwrap().unwrap();
        let steps = user.disk.steps;
        user.disk.trouble = None;
        let (mut whole, mut parts) = (vec![], vec![]);
        for (path, file) in user.disk.files.iter().filter(|(path, _)| path.contains("dump")) {
            let is_whole = crate::dump::Dump::parse(&file.bytes).is_ok();
            if is_whole { whole.push(path) } else { parts.push(path) }
        }
        assert_eq!(whole.len(), 1, "{at} {why}: {said}");
        assert!(said.contains(&format!("is in {}", whole[0])), "{at}: {said}");
        parts.iter().for_each(|path| assert!(said.contains(&format!("a part of it is in {path}"))));
        let is_home = whole[0].starts_with("/h/");
        assert!(is_home || why == "disk error", "{at} {why}: {said}");
        assert_eq!(said.contains("not in /h: disk error"), !is_home, "{said}");
        assert_eq!(said.contains(", which a halt empties"), !is_home, "{said}");
        assert!(!is_home || parts.is_empty(), "{said}");
        steps
    };
    let steps = rescued(usize::MAX, "", usize::MAX);
    assert_eq!(rescued(usize::MAX, "", 0), steps);
    assert!(steps > 3);
    for why in ["interrupted", "disk error"] {
        for at in 1..=steps {
            rescued(at, why, usize::MAX);
            rescued(at, why, 0);
        }
    }
}

/// When nothing can be written whole, what there is stays and is named.
#[test]
fn a_part_of_a_rescue_is_called_so() {
    let mut user = changed();
    user.disk.faults = vec![
        ("write /d/acme.dump.1.0", "file system full"),
        ("create /tmp/acme.dump.1.0", "permission denied"),
    ];
    assert_eq!(
        user.session.rescue(&mut user.disk),
        Err("/d: file system full; /tmp: permission denied; what isn't saved is lost; a part of it \
             is in /d/acme.dump.1.0"
            .into())
    );
    assert!(user.disk.said("/d/acme.dump.1.0").starts_with("acme dump 1\n"));
}

/// More windows than `Load` takes are written all the same, and that is said.
#[test]
fn a_rescue_that_is_too_large_says_so() {
    let mut user = changed();
    let id = user.session.editor.windows().next().unwrap();
    for _ in 0..1000 {
        user.session.editor.open_twin(id).unwrap();
    }
    let said = user.session.rescue(&mut user.disk).unwrap().unwrap();
    assert_eq!(said, "what isn't saved is in /d/acme.dump.1.0, which is too large for Load");
}

/// The files for a program, while another ends too, in the middle of a step.
struct Racing<'a> {
    disk: &'a mut Disk,
    pid: u64,
    at: usize,
    other: Option<Session>,
}

impl Racing<'_> {
    fn step(&mut self) -> &mut Disk {
        self.at = self.at.wrapping_sub(1);
        if self.at == 0
            && let Some(mut other) = self.other.take()
        {
            let mut files = Racing { disk: self.disk, pid: 2, at: 0, other: None };
            assert!(other.rescue(&mut files).is_ok());
        }
        self.disk
    }
}

impl Files for Racing<'_> {
    fn show(&mut self, _: &mut Editor) {}
    fn point(&mut self, _: i32, _: i32) {}
    fn pid(&mut self) -> u64 {
        self.pid
    }
    fn snarf(&mut self) -> Result<Option<Vec<u8>>, Reason> {
        self.disk.snarf()
    }
    fn set_snarf(&mut self, bytes: &[u8]) -> Result<(), Reason> {
        self.disk.set_snarf(bytes)
    }
    fn now(&mut self) -> u64 {
        0
    }
    fn stat(&mut self, path: &str) -> Result<OwnedStat, Reason> {
        self.step().stat(path)
    }
    fn read(&mut self, path: &str) -> Result<Vec<u8>, Reason> {
        self.step().read(path)
    }
    fn start(&mut self, path: &str, to: &mut [u8]) -> Result<usize, Reason> {
        self.step().start(path, to)
    }
    fn list(
        &mut self,
        path: &str,
        each: &mut dyn FnMut(&str, bool) -> Result<(), Reason>,
    ) -> Result<(), Reason> {
        self.step().list(path, each)
    }
    fn check_writable(&mut self, path: &str) -> Result<(), Reason> {
        self.step().check_writable(path)
    }
    fn write(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Reason> {
        self.step().write(path, mode, pieces)
    }
    fn write_by(&mut self, path: &str, mode: u32, give: &mut Give) -> Result<(), Reason> {
        self.step().write_by(path, mode, give)
    }
    fn set_mode(&mut self, path: &str, mode: u32) -> Result<(), Reason> {
        self.step().set_mode(path, mode)
    }
    fn replace(&mut self, _: &str, _: &str, _: u32) -> Result<(), Reason> {
        panic!("a rescue replaces nothing")
    }
    fn remove(&mut self, path: &str) -> Result<(), Reason> {
        self.step().remove(path)
    }
}

/// Two programs that end at once lose neither's text, nor an older dump.
#[test]
fn two_rescues_at_once_are_both_there() {
    for at in 1.. {
        let [mut a, b] = ["text of A", "text of B"].map(|text| {
            let (mut user, id) = User::with_file("old\n");
            user.edit(id, text);
            user
        });
        a.disk.put("/d/acme.dump", 0o600, b"acme dump 1\nOLD\n");
        let User { session, disk } = &mut a;
        let mut files = Racing { disk, pid: 1, at, other: Some(b.session) };
        assert!(session.rescue(&mut files).is_ok());
        if files.other.is_some() {
            return assert!(at > 5);
        }
        assert!(a.disk.said("/d/acme.dump").contains("OLD"));
        for (pid, text) in [(1, "text of A"), (2, "text of B")] {
            let mut files =
                a.disk.files.iter().filter(|(path, _)| path.ends_with(&format!(".{pid}")));
            let (path, file) = files.next().unwrap();
            assert!(String::from_utf8_lossy(&file.bytes).contains(text), "{at} {path}");
        }
    }
}

/// A new file that an earlier program left stays as it is.
#[test]
fn a_new_file_that_was_left_is_not_written_over() {
    let (mut user, id) = User::with_file("old\n");
    user.disk.put("/d/f.~0.1", 0o644, b"left\n");
    user.edit(id, "new\n");
    user.run(id, "Put");
    assert_eq!(user.disk.said("/d/f.~0.1") + &user.disk.said("/d/f"), "left\nnew\n");
    assert!(!user.disk.files.contains_key("/d/f.~0.2"));
}
