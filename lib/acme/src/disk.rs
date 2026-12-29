//! Files in memory, and what the commands do with them.

extern crate std;

use std::collections::BTreeMap;
use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use command::{Error as Reason, OwnedStat};
use input::{Key, Pointer};
use ninep::{DMDIR, Qid, Stat};

use crate::editor::{Editor, TextId, WindowId};
use crate::session::{Files, Session};

struct File {
    id: u64,
    version: u32,
    mode: u32,
    bytes: Vec<u8>,
}

/// Files by their paths.  What is done to them is noted.
#[derive(Default)]
struct Disk {
    files: BTreeMap<String, File>,
    last_id: u64,
    done: Vec<String>,
    /// What fails, as `write /a.~new`, and with what.  A write that fails has emptied the file.
    faults: Vec<(&'static str, &'static str)>,
    /// The device of files whose name ends so.
    elsewhere: Option<&'static str>,
}

impl Disk {
    fn new(files: &[(&str, &str)]) -> Disk {
        let mut disk = Disk::default();
        for (path, text) in files {
            disk.put(path, 0o644, text.as_bytes());
        }
        disk
    }

    fn put(&mut self, path: &str, mode: u32, bytes: &[u8]) {
        self.last_id += 1;
        let mode = if path.ends_with('/') { mode | DMDIR } else { mode };
        let path = path.strip_suffix('/').filter(|path| !path.is_empty()).unwrap_or(path);
        let new = File { id: self.last_id, version: 0, mode, bytes: vec![] };
        let file = self.files.entry(path.into()).or_insert(new);
        file.version += 1;
        file.bytes = bytes.to_vec();
    }

    fn said(&self, path: &str) -> String {
        String::from_utf8(self.files[path].bytes.clone()).unwrap()
    }

    fn act(&mut self, what: &str, path: &str) -> Result<(), Reason> {
        let line = format!("{what} {path}");
        let fault = self.faults.iter().find(|(at, _)| *at == line);
        self.done.push(line);
        fault.map_or(Ok(()), |(_, why)| Err((*why).into()))
    }

    fn file(&mut self, path: &str) -> Result<&mut File, Reason> {
        self.files.get_mut(path).ok_or_else(|| "file does not exist".into())
    }
}

impl Files for Disk {
    fn stat(&mut self, path: &str) -> Result<OwnedStat, Reason> {
        let dev = self.elsewhere.is_some_and(|end| path.ends_with(end)).into();
        let file = self.file(path)?;
        let qid = Qid { path: file.id, version: file.version, ty: (file.mode >> 24) as u8 };
        let name = path.rsplit('/').next().unwrap();
        let (mode, length) = (file.mode, file.bytes.len() as u64);
        let stat = Stat { qid, dev, mode, length, name, ..Stat::unchanged() };
        Ok(OwnedStat::from(&stat))
    }

    fn read(&mut self, path: &str) -> Result<Vec<u8>, Reason> {
        self.act("read", path)?;
        Ok(self.file(path)?.bytes.clone())
    }

    fn list(&mut self, path: &str) -> Result<Vec<OwnedStat>, Reason> {
        self.act("list", path)?;
        let is_in = |held: &&String| {
            held.rsplit_once('/').is_some_and(|(dir, name)| dir == path && !name.is_empty())
        };
        let paths: Vec<_> = self.files.keys().filter(is_in).rev().cloned().collect();
        paths.iter().map(|path| self.stat(path)).collect()
    }

    fn check_writable(&mut self, path: &str) -> Result<(), Reason> {
        self.act("check", path)
    }

    fn write(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Reason> {
        let result = self.act("write", path);
        let bytes = if result.is_ok() { pieces.concat() } else { vec![] };
        self.put(path, mode & !0o022, &bytes);
        result
    }

    fn set_mode(&mut self, path: &str, mode: u32) -> Result<(), Reason> {
        self.act("mode", path)?;
        self.file(path)?.mode = mode;
        Ok(())
    }

    fn replace(&mut self, path: &str, new: &str) -> Result<(), Reason> {
        self.act("replace", path)?;
        let mut file = self.files.remove(new).unwrap();
        file.version += 1;
        self.files.insert(path.into(), file);
        Ok(())
    }

    fn remove(&mut self, path: &str) -> Result<(), Reason> {
        self.act("remove", path)?;
        self.files.remove(path);
        Ok(())
    }
}

/// A user who has a session started in `/d`.
struct User {
    session: Session,
    disk: Disk,
}

impl User {
    fn new(files: &[(&str, &str)]) -> User {
        let mut editor = Editor::new(2).unwrap();
        editor.resize(1600, 900).unwrap();
        User { session: Session::new(editor, "/d".into()), disk: Disk::new(files) }
    }

    /// With one window, for the file `/d/f`.
    fn with_file(text: &str) -> (User, WindowId) {
        let mut user = User::new(&[("/d/f", text)]);
        let id = user.open("f");
        user.disk.done.clear();
        (user, id)
    }

    fn open(&mut self, name: &str) -> WindowId {
        self.session.open(name, &mut self.disk);
        self.session.editor.windows().last().unwrap()
    }

    fn names(&mut self) -> Vec<String> {
        let ids: Vec<_> = self.session.editor.windows().collect();
        ids.into_iter().map(|id| self.name(id)).collect()
    }

    fn name(&mut self, id: WindowId) -> String {
        String::from_utf8(self.session.editor.name(id).unwrap().to_vec()).unwrap()
    }

    fn text(&mut self, text: TextId) -> String {
        let len = self.session.editor.text(text).unwrap().len();
        String::from_utf8(self.session.editor.bytes(text, 0..len).unwrap().to_vec()).unwrap()
    }

    fn body(&mut self, id: WindowId) -> String {
        self.text(TextId::Body(id))
    }

    /// What is said in the directory `dir`, which is then forgotten.
    fn errors(&mut self, dir: &str) -> String {
        let name = format!("{dir}/+Errors");
        let ids: Vec<_> = self.session.editor.windows().collect();
        let Some(id) = ids.into_iter().find(|&id| self.name(id) == name) else {
            return String::new();
        };
        let said = self.body(id);
        self.session.editor.close(id).unwrap();
        said
    }

    fn edit(&mut self, id: WindowId, new: &str) {
        let body = TextId::Body(id);
        let len = self.session.editor.text(body).unwrap().len();
        self.session.editor.end_group(body).unwrap();
        self.session.editor.change(body, 0..len, new.as_bytes()).unwrap();
    }

    fn is_unsaved(&self, id: WindowId) -> bool {
        self.session.editor.is_unsaved(id).unwrap()
    }

    /// Sweep a button over all of a text, and return whether the program is to end.
    fn sweep(&mut self, text: TextId, button: u32) -> bool {
        let area = self.session.editor.desk.pane(text).unwrap().area();
        let left = area.left + crate::view::BAR as i32 + 5;
        let mut is_end = false;
        for (x, y, buttons) in [
            (left, area.top, 0),
            (left, area.top, button),
            (area.right - 1, area.bottom - 1, button),
            (area.right - 1, area.bottom - 1, 0),
        ] {
            is_end |= self.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut self.disk);
        }
        is_end
    }

    /// Sweep button 2 over a command in the tag of a window, where it isn't before and after, and
    /// return whether the program is to end.
    fn run(&mut self, id: WindowId, command: &str) -> bool {
        let tag = TextId::Tag(id);
        let start = self.text(tag).len();
        self.session.editor.change(tag, start..start, command.as_bytes()).unwrap();
        let is_end = self.sweep_word(tag, command);
        let len = self.text(tag).len();
        self.session.editor.change(tag, len - command.len()..len, b"").unwrap();
        is_end
    }

    /// Sweep button 2 over the last `word` of a text, and return whether the program is to end.
    fn sweep_word(&mut self, text: TextId, word: &str) -> bool {
        let start = self.text(text).rfind(word).unwrap();
        let [from, to] = [start, start + word.len()]
            .map(|at| self.session.editor.spot(text, at).unwrap().unwrap());
        let mut is_end = false;
        for ((x, y), buttons) in [(from, 0), (from, 2), (to, 2), (to, 0)] {
            is_end |= self.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut self.disk);
        }
        is_end
    }
}

#[test]
fn files_and_directories_are_opened_by_their_names() {
    let files = [("/d/", ""), ("/d/b", "2\n"), ("/d/a", "1\n"), ("/d/s/", ""), ("/d/s/x", "")];
    let mut user = User::new(&files);
    let dir = user.open(".");
    assert_eq!((user.name(dir).as_str(), user.body(dir).as_str()), ("/d/", "a\nb\ns/\n"));
    for name in ["a", "s", "/d/s/../b", "none", "a"] {
        user.open(name);
    }
    let mut names = user.names();
    names.sort_unstable();
    assert_eq!(names, ["/d/", "/d/a", "/d/b", "/d/none", "/d/s/"]);
    assert_eq!(user.errors("/d"), "");
    user.disk.faults = vec![("read /d/s/x", "disk error")];
    user.open("s/x");
    user.open("a b");
    assert_eq!(
        user.errors("/d"),
        "/d/s/x: disk error\na b: a file name with a blank in it can't be used\n"
    );
}

#[test]
fn a_name_is_opened_by_button_3_from_the_directory_of_its_window() {
    let mut user = User::new(&[("/e/", ""), ("/e/s/", ""), ("/e/s/x", "text\n"), ("/d/s/", "")]);
    let e = user.open("/e");
    assert!(!user.sweep(TextId::Body(e), 4));
    let mut names = user.names();
    names.sort_unstable();
    assert_eq!(names, ["/e/", "/e/s/"]);
    user.edit(e, "none");
    user.sweep(TextId::Body(e), 4);
    user.edit(e, "s s");
    user.sweep(TextId::Body(e), 4);
    assert_eq!((user.names().len(), user.errors("/e").as_str()), (2, ""));
}

#[test]
fn put_replaces_the_file_and_keeps_its_mode() {
    let (mut user, id) = User::with_file("old\n");
    user.disk.file("/d/f").unwrap().mode = 0o775;
    user.edit(id, "new\n");
    assert!(user.is_unsaved(id));
    user.run(id, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.is_unsaved(id)), ("new\n", false));
    assert_eq!(user.disk.files["/d/f"].mode, 0o775);
    assert_eq!(user.disk.done, ["check /d/f", "write /d/f.~new", "mode /d/f.~new", "replace /d/f"]);
    user.edit(id, "newer\n");
    user.run(id, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("newer\n", ""));
    assert_eq!(user.disk.files.len(), 1);
    user.session.editor.desk.window_mut(id).unwrap().body.undo(false);
    assert!(user.is_unsaved(id));
}

#[test]
fn put_makes_a_new_file() {
    let mut user = User::new(&[]);
    let id = user.open("new");
    user.edit(id, "text\n");
    user.run(id, "Put");
    assert_eq!((user.disk.said("/d/new").as_str(), user.is_unsaved(id)), ("text\n", false));
}

#[test]
fn a_file_that_somebody_changed_needs_a_second_put() {
    let (mut user, id) = User::with_file("old\n");
    user.edit(id, "mine\n");
    user.disk.put("/d/f", 0o644, b"new\n");
    let changed = "/d/f: not written, as it has changed; Put again to do so\n";
    user.run(id, "Put");
    assert_eq!((user.errors("/d").as_str(), user.disk.said("/d/f").as_str()), (changed, "new\n"));
    user.disk.put("/d/f", 0o644, b"new\n");
    user.run(id, "Put");
    assert_eq!(user.errors("/d"), changed);
    assert!(user.is_unsaved(id));
    user.run(id, "Put");
    assert_eq!((user.errors("/d").as_str(), user.disk.said("/d/f").as_str()), ("", "mine\n"));
    assert!(!user.is_unsaved(id));
}

#[test]
fn put_elsewhere_leaves_the_window_unsaved() {
    let (mut user, id) = User::with_file("old\n");
    user.disk.put("/d/other", 0o644, b"other\n");
    user.edit(id, "new\n");
    user.run(id, "Put copy");
    assert_eq!((user.disk.said("/d/copy").as_str(), user.is_unsaved(id)), ("new\n", true));
    user.run(id, "Put other");
    assert_eq!(
        user.errors("/d"),
        "/d/other: not written, as there is such a file; Put again to do so\n"
    );
    assert_eq!(user.disk.said("/d/other"), "other\n");
    user.run(id, "Put other");
    assert_eq!((user.disk.said("/d/other").as_str(), user.is_unsaved(id)), ("new\n", true));
    user.run(id, "Put");
    assert!(!user.is_unsaved(id));
}

#[test]
fn a_put_that_fails_leaves_the_old_file() {
    for (fault, why) in [
        ("check /d/f", "permission denied"),
        ("write /d/f.~new", "file system full"),
        ("replace /d/f", "disk error"),
    ] {
        let (mut user, id) = User::with_file("old\n");
        user.edit(id, "new\n");
        user.disk.faults = vec![(fault, why)];
        user.run(id, "Put");
        assert_eq!(user.errors("/d"), format!("/d/f: {why}\n"));
        assert_eq!((user.disk.said("/d/f").as_str(), user.is_unsaved(id)), ("old\n", true));
        assert_eq!(user.disk.files.len(), 1, "{fault}");
        user.disk.faults.clear();
        user.run(id, "Put");
        assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("new\n", ""));
    }
}

#[test]
fn a_file_that_cannot_be_replaced_is_written_in_place() {
    let denied = |fault| (fault, "permission denied");
    for (faults, elsewhere, why) in [
        (vec![denied("write /d/f.~new")], None, "permission denied"),
        (vec![denied("replace /d/f")], None, "permission denied"),
        (vec![], Some(".~new"), "new files go to another directory"),
    ] {
        let (mut user, id) = User::with_file("old\n");
        user.edit(id, "new\n");
        (user.disk.faults, user.disk.elsewhere) = (faults, elsewhere);
        user.run(id, "Put");
        assert_eq!(user.errors("/d"), format!("/d/f: written in place: {why}\n"));
        assert_eq!((user.disk.said("/d/f").as_str(), user.is_unsaved(id)), ("new\n", false));
    }
}

#[test]
fn a_write_in_place_that_breaks_off_leaves_the_text_unsaved() {
    let (mut user, id) = User::with_file("old\n");
    user.disk.faults =
        vec![("write /d/f.~new", "permission denied"), ("write /d/f", "file system full")];
    user.run(id, "Put");
    assert_eq!(user.errors("/d"), "/d/f: file system full\n");
    assert!(user.is_unsaved(id));
    user.disk.faults.clear();
    user.run(id, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("old\n", ""));
}

#[test]
fn get_is_one_undo_and_asks_before_it_loses_changes() {
    let (mut user, id) = User::with_file("1\n2\n3\n4\n");
    user.edit(id, "mine\n");
    user.disk.put("/d/f", 0o644, b"1\ntwo\n3\n4\n");
    user.run(id, "Get");
    assert_eq!(
        (user.body(id).as_str(), user.errors("/d").as_str()),
        ("mine\n", "/d/f: changes are not saved\n")
    );
    user.run(id, "Get");
    assert_eq!((user.body(id).as_str(), user.is_unsaved(id)), ("1\ntwo\n3\n4\n", false));
    user.session.editor.desk.window_mut(id).unwrap().body.undo(false);
    assert_eq!((user.body(id).as_str(), user.is_unsaved(id)), ("mine\n", true));
    user.session.editor.desk.window_mut(id).unwrap().body.undo(true);
    assert!(!user.is_unsaved(id));
    user.run(id, "Put");
    assert_eq!(user.errors("/d"), "");
}

#[test]
fn get_of_another_file_keeps_the_name() {
    let (mut user, id) = User::with_file("old\n");
    user.disk.put("/d/other", 0o644, b"other\n");
    user.run(id, "Get other");
    assert_eq!((user.name(id).as_str(), user.body(id).as_str()), ("/d/f", "other\n"));
    assert!(user.is_unsaved(id));
    user.run(id, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("other\n", ""));
    user.run(id, "Get none");
    assert_eq!(user.errors("/d"), "/d/none: file does not exist\n");
}

#[test]
fn get_lists_a_directory_again() {
    let mut user = User::new(&[("/d/", ""), ("/d/a", "")]);
    let id = user.open(".");
    user.disk.put("/d/b/", 0o755, b"");
    user.run(id, "Get");
    assert_eq!((user.name(id).as_str(), user.body(id).as_str()), ("/d/", "a\nb/\n"));
    assert!(!user.is_unsaved(id));
    user.run(id, "Put");
    assert_eq!(user.errors("/d"), "/d: is a directory\n");
}

#[test]
fn putall_writes_what_has_changed_and_has_a_file() {
    let mut user = User::new(&[("/d/", ""), ("/d/a", "a\n"), ("/d/b", "b\n"), ("/d/c", "c\n")]);
    let [a, b, c, new, dir] = ["a", "b", "c", "new", "."].map(|name| {
        user.open(name);
        let ids: Vec<_> = user.session.editor.windows().collect();
        ids.into_iter().max_by_key(|id| id.0).unwrap()
    });
    for id in [a, c, new, dir] {
        user.edit(id, "text\n");
    }
    user.disk.done.clear();
    user.run(b, "Putall");
    assert_eq!([a, b, c, new].map(|id| user.is_unsaved(id)), [false, false, false, true]);
    assert_eq!(user.disk.said("/d/a") + &user.disk.said("/d/b"), "text\nb\n");
    assert_eq!(user.errors("/d"), "");
}

#[test]
fn exit_tells_once_of_changes() {
    let (mut user, id) = User::with_file("old\n");
    user.edit(id, "new\n");
    assert!(!user.run(id, "Exit"));
    assert_eq!(user.errors("/d"), "/d/f: changes are not saved\n");
    assert!(user.run(id, "Exit"));
    let (mut user, id) = User::with_file("old\n");
    assert!(user.run(id, "Exit"));
}

#[test]
fn exit_names_all_windows_and_warns_again_of_one_that_changed() {
    let (mut user, f) = User::with_file("old\n");
    user.disk.put("/d/g", 0o644, b"old\n");
    user.open("g");
    let g = user.session.editor.windows().find(|&id| id != f).unwrap();
    user.edit(f, "new\n");
    user.edit(g, "new\n");
    assert!(!user.run(f, "Exit"));
    let said = user.errors("/d");
    let mut lines: Vec<_> = said.lines().collect();
    lines.sort_unstable();
    assert_eq!(lines, ["/d/f: changes are not saved", "/d/g: changes are not saved"]);
    user.edit(g, "newer\n");
    assert!(!user.run(f, "Exit"));
    assert_eq!(user.errors("/d"), "/d/g: changes are not saved\n");
    assert!(user.run(f, "Exit"));
}

/// Both windows of a column are named before it goes, wherever their messages do.
#[test]
fn delcol_names_all_windows() {
    let (mut user, f) = User::with_file("old\n");
    user.disk.put("/d/g", 0o644, b"old\n");
    user.disk.put("/d/h", 0o644, b"old\n");
    let mut ids = vec![f];
    for name in ["g", "h"] {
        user.open(name);
        ids.push(user.session.editor.windows().max_by_key(|id| id.0).unwrap());
    }
    user.edit(ids[0], "new\n");
    user.edit(ids[2], "new\n");
    user.run(f, "Delcol");
    let mut said: Vec<_> = user.errors("/d").lines().map(String::from).collect();
    said.sort_unstable();
    assert_eq!(said, ["/d/f: changes are not saved", "/d/h: changes are not saved"]);
    assert_eq!(user.names().len(), 3);
    let column = user.session.editor.desk.column_of(TextId::Body(f)).unwrap();
    user.sweep_word(TextId::Column(column), "Delcol");
    assert_eq!(user.names().len(), 0);
}

/// What could not be undone is asked for twice, and leaves the text alone the first time.
#[test]
fn get_of_what_cannot_be_undone_needs_to_be_asked_for_twice() {
    let (mut user, id) = User::with_file("old\n");
    user.disk.put("/d/large", 0o644, &b"line\n".repeat(2 << 20));
    user.run(id, "Get large");
    assert_eq!(user.errors("/d"), "/d/large: too large to undo, do it again to have it done\n");
    assert_eq!(user.body(id), "old\n");
    assert!(!user.is_unsaved(id));
    user.run(id, "Get large");
    assert_eq!((user.body(id).len(), user.errors("/d").as_str()), (10 << 20, ""));
}

#[test]
fn new_opens_files_and_other_words_are_unknown() {
    let (mut user, id) = User::with_file("");
    user.disk.put("/d/a", 0o644, b"a\n");
    user.run(id, "New a b");
    let mut names = user.names();
    names.sort_unstable();
    assert_eq!(names, ["/d/a", "/d/b", "/d/f"]);
    user.run(id, "ls -l");
    assert_eq!(user.errors("/d"), "ls: unknown command\n");
}

#[test]
fn want_of_memory_is_said_once() {
    let (mut user, _) = User::with_file("");
    for _ in 0..3 {
        user.session.heed::<()>(Err(crate::editor::Error::NoMemory));
    }
    assert_eq!(user.errors("/d"), "out of memory\n");
    user.session.key(Key::Up(""));
    user.session.heed::<()>(Err(crate::editor::Error::NoMemory));
    assert_eq!(user.errors("/d"), "out of memory\n");
}

/// Whatever two texts are, putting what differs in place of what did makes one the other, and
/// nothing is cut where a character may be.
#[test]
fn only_the_lines_that_differ_are_changed() {
    let mut random = crate::tests::Random::new(5);
    let mut text = |most| -> Vec<u8> {
        (0..random.below(most)).map(|_| b"\n\na\xc3\xa9"[random.below(5)]).collect()
    };
    for _ in 0..20_000 {
        let (old, new) = (text(12), text(12));
        for cut in 0..=old.len() {
            let pieces = [&old[..cut], &old[cut..]];
            let (from, to) = crate::session::difference(pieces, &new);
            let made = [&old[..from.start], &new[to.clone()], &old[from.end..]].concat();
            assert_eq!(made, new, "{old:?}");
            assert!(old != new || from.is_empty() && to.is_empty());
            let mut held = edittext::Text::new(old.clone(), 1000).unwrap();
            held.change(from, &new[to]).unwrap();
            assert_eq!(held.bytes(0..usize::MAX), new, "{old:?}");
        }
    }
    let body = |text: &str| crate::session::difference([text.as_bytes(), b""], b"a\nB\nc\n");
    assert_eq!(body("a\nb\nc\n"), (2..4, 2..4));
    assert_eq!(body("a\nB\nc\nd\n"), (6..8, 6..6));
}
