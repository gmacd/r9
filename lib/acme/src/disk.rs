//! Files in memory, and what the commands do with them.

mod dumped;
mod edited;
mod looked;
mod served;
mod shared;
mod snarfed;

extern crate std;

use std::collections::BTreeMap;
use std::format;
use std::ops::Range;
use std::string::String;
use std::vec;
use std::vec::Vec;

use command::{Error as Reason, OwnedStat};
use input::{Key, Pointer};
use ninep::{DMDIR, DMTMP, Qid, Stat};

use crate::editor::{Editor, TextId, WindowId, copied};
use crate::session::{Files, Give, Session};
use crate::testalloc::with_allocations;

struct File {
    id: u64,
    version: u32,
    mode: u32,
    /// When it was changed last, in seconds.
    mtime: u32,
    bytes: Vec<u8>,
}

/// What a server does when a step fails, and the ones after it.
#[derive(Default, Clone, Copy)]
struct Trouble {
    /// The step, from 1.
    at: usize,
    why: &'static str,
    /// Whether nothing can be changed after it.
    is_lasting: bool,
}

/// Files by their paths.  What is done to them is noted.
#[derive(Default)]
struct Disk {
    files: BTreeMap<String, File>,
    last_id: u64,
    done: Vec<String>,
    /// What fails, as `write /a.~0.1`, and with what.  A write that fails has written the half.
    faults: Vec<(&'static str, &'static str)>,
    steps: usize,
    trouble: Option<Trouble>,
    /// Paths that lead to the files with these ids.
    bound: Vec<(&'static str, u64)>,
    /// The directories that `/d` leads to, if it is not only itself, and the one of them that takes
    /// new files.
    union: Option<([&'static str; 2], &'static str)>,
    /// What somebody else writes while a new file is written.
    meddler: Option<(&'static str, &'static [u8])>,
    /// The device that all is on, if it isn't a mount.
    device: Option<u8>,
    /// The files that were asked for.
    asked: Vec<String>,
    /// The number of the program.
    pid: u64,
    /// The time in seconds that new files get.
    clock: u32,
    /// The time, and how long each step takes.
    now: u64,
    pace: u64,
    /// Where the mouse was moved to last.
    pointed: Option<(i32, i32)>,
    /// What was cut last in any program, if there is a place for it, and the most it takes.
    snarf: Option<Vec<u8>>,
    snarf_max: usize,
    /// Why the place for it can't be opened.
    snarf_fault: Option<&'static str>,
}

fn split(path: &str) -> (&str, &str) {
    path.rsplit_once('/').unwrap()
}

impl Disk {
    fn new(files: &[(&str, &str)]) -> Disk {
        let mut disk = Disk::default();
        for (path, text) in files {
            disk.put(path, 0o644, text.as_bytes());
        }
        disk
    }

    /// Have a file be there, whatever paths lead to.
    fn put(&mut self, path: &str, mode: u32, bytes: &[u8]) {
        self.last_id += 1;
        let mode = if path.ends_with('/') { mode | DMDIR } else { mode };
        let path = path.strip_suffix('/').filter(|path| !path.is_empty()).unwrap_or(path);
        let new = File { id: self.last_id, version: 0, mode, mtime: 0, bytes: vec![] };
        let file = self.files.entry(path.into()).or_insert(new);
        file.version += 1;
        file.mtime = self.clock;
        file.bytes = bytes.to_vec();
    }

    fn said(&self, path: &str) -> String {
        String::from_utf8(self.files[path].bytes.clone()).unwrap()
    }

    /// Do a step, which may fail.
    fn act(&mut self, what: &str, path: &str) -> Result<(), Reason> {
        self.steps += 1;
        self.now += self.pace;
        let line = format!("{what} {path}");
        let fault = self.faults.iter().find(|(at, _)| *at == line).map(|(_, why)| *why);
        let is_change = !["stat", "read", "list", "check"].contains(&what);
        let steps = self.steps;
        let is_now = |trouble: &Trouble| {
            trouble.at == steps || trouble.is_lasting && is_change && trouble.at < steps
        };
        let trouble = self.trouble.filter(is_now).map(|trouble| trouble.why);
        if what != "stat" {
            self.done.push(line);
        }
        fault.or(trouble).map_or(Ok(()), |why| Err(why.into()))
    }

    /// Where the file is that `path` leads to.
    fn place(&self, path: &str) -> Option<String> {
        if let Some((_, id)) = self.bound.iter().find(|(at, _)| *at == path) {
            return self.files.iter().find(|(_, file)| file.id == *id).map(|(at, _)| at.clone());
        }
        let (dir, name) = split(path);
        let dirs = self.union.filter(|_| dir == "/d").map(|(dirs, _)| dirs);
        let mut places = dirs.unwrap_or([dir; 2]).map(|dir| format!("{dir}/{name}")).into_iter();
        places.find(|place| self.files.contains_key(place))
    }

    fn file(&mut self, path: &str) -> Result<&mut File, Reason> {
        let place = self.place(path).ok_or("file does not exist")?;
        Ok(self.files.get_mut(&place).unwrap())
    }

    fn stat_now(&mut self, path: &str) -> Result<OwnedStat, Reason> {
        self.act("stat", path)?;
        let ty = self.device.unwrap_or(b'M').into();
        let file = self.file(path)?;
        let qid = Qid { path: file.id, version: file.version, ty: (file.mode >> 24) as u8 };
        let (mode, mtime, length) = (file.mode, file.mtime, file.bytes.len() as u64);
        let stat = Stat { ty, qid, mode, mtime, length, name: split(path).1, ..Stat::unchanged() };
        Ok(OwnedStat::from(&stat))
    }

    /// Do [`rename`](Disk::rename), and give the file `mode` with it.
    fn place_as(&mut self, path: &str, name: &str, mode: u32) -> Result<(), Reason> {
        let id = self.file(path).map(|file| file.id);
        self.rename(path, name)?;
        if mode != Stat::unchanged().mode {
            self.act("mark", path)?;
            self.files.values_mut().find(|file| Ok(file.id) == id).unwrap().mode = mode;
        }
        Ok(())
    }

    /// Give the file that `path` leads to another name, where it is.
    fn rename(&mut self, path: &str, name: &str) -> Result<(), Reason> {
        self.act("rename", path)?;
        let from = self.place(path).ok_or("file does not exist")?;
        let to = format!("{}/{name}", split(&from).0);
        if self.files.contains_key(&to) {
            return Err("file already exists".into());
        }
        let mut file = self.files.remove(&from).unwrap();
        file.version += 1;
        self.files.insert(to, file);
        Ok(())
    }

    fn write_now(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Reason> {
        self.act("create", path)?;
        let (dir, name) = split(path);
        let new = self.union.filter(|_| dir == "/d").map_or(dir, |(_, dir)| dir);
        let place = self.place(path).unwrap_or_else(|| format!("{new}/{name}"));
        let bytes = pieces.concat();
        let result = self.act("write", path);
        let len = if result.is_ok() { bytes.len() } else { bytes.len() / 2 };
        self.put(&place, mode & !0o022, &bytes[..len]);
        if let Some((path, bytes)) = self.meddler.take() {
            self.put(path, 0o644, bytes);
        }
        result
    }

    /// As `diskfs -r` does it with the file `/d/f`.
    fn settle(&mut self) {
        if let Some(old) = self.files.remove("/d/f.~old") {
            self.files.entry("/d/f".into()).or_insert(old);
        }
        let is_there = self.files.contains_key("/d/f");
        self.files
            .retain(|path, file| !is_there || !path.ends_with(".~0.1") || file.mode & DMTMP == 0);
    }

    /// As `libr9` does it.
    fn finish(&mut self, path: &str) -> Result<(), Reason> {
        let aside = format!("{path}.~old");
        let old = match self.stat_now(&aside) {
            Err(err) if err.is_not_found() => return Ok(()),
            old => old?,
        };
        match self.stat_now(path) {
            Err(err) if err.is_not_found() => self.rename(&aside, split(path).1),
            Err(err) => Err(err),
            Ok(held) if held.is_same_file(&old) => Ok(()),
            Ok(_) => self.remove(&aside),
        }
    }
}

impl Files for Disk {
    fn show(&mut self, editor: &mut Editor) {
        let notice = editor.desk.notice.as_ref().unwrap().text();
        let said = String::from_utf8(notice.slices(0..notice.len()).concat()).unwrap();
        self.done.push(said.trim().into());
    }

    fn point(&mut self, x: i32, y: i32) {
        self.pointed = Some((x, y));
    }

    fn snarf(&mut self) -> Result<Option<Vec<u8>>, Reason> {
        self.snarf_fault.map_or(Ok(self.snarf.clone()), |why| Err(why.into()))
    }

    /// What there is room for stays, as in the window system.
    fn set_snarf(&mut self, bytes: &[u8]) -> Result<(), Reason> {
        if let Some(why) = self.snarf_fault {
            return Err(why.into());
        }
        let snarf = self.snarf.as_mut().ok_or("file does not exist")?;
        *snarf = bytes[..bytes.len().min(self.snarf_max)].to_vec();
        if bytes.len() > self.snarf_max { Err("too much text for snarf".into()) } else { Ok(()) }
    }

    fn now(&mut self) -> u64 {
        self.now
    }

    fn stat(&mut self, path: &str) -> Result<OwnedStat, Reason> {
        self.asked.push(path.into());
        self.stat_now(path).or_else(|err| {
            if err.is_not_found() {
                self.finish(path)?;
            }
            self.stat_now(path)
        })
    }

    fn read(&mut self, path: &str) -> Result<Vec<u8>, Reason> {
        self.act("read", path)?;
        Ok(copied([&self.file(path)?.bytes, b""]).map_err(|_| command::ERR_NOMEM)?)
    }

    fn list(
        &mut self,
        path: &str,
        each: &mut dyn FnMut(&str, bool) -> Result<(), Reason>,
    ) -> Result<(), Reason> {
        self.act("list", path)?;
        for (held, file) in self.files.iter().rev() {
            if let (dir, name) = split(held)
                && dir == path
                && !name.is_empty()
            {
                each(name, file.mode & DMDIR != 0)?;
            }
        }
        Ok(())
    }

    fn check_writable(&mut self, path: &str) -> Result<(), Reason> {
        self.act("check", path)
    }

    fn write(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Reason> {
        with_allocations(usize::MAX, || self.write_now(path, mode, pieces))
    }

    fn pid(&mut self) -> u64 {
        self.pid
    }

    fn start(&mut self, path: &str, to: &mut [u8]) -> Result<usize, Reason> {
        self.act("read", path)?;
        let bytes = &self.file(path)?.bytes;
        let len = bytes.len().min(to.len());
        to[..len].copy_from_slice(&bytes[..len]);
        Ok(len)
    }

    fn write_by(&mut self, path: &str, mode: u32, give: &mut Give) -> Result<(), Reason> {
        let mut bytes = vec![];
        give(&mut |piece| {
            with_allocations(usize::MAX, || bytes.extend_from_slice(piece));
            Ok(())
        })?;
        self.write(path, mode, [&bytes, b""])
    }

    fn set_mode(&mut self, path: &str, mode: u32) -> Result<(), Reason> {
        self.act("mode", path)?;
        let file = self.file(path)?;
        if mode != Stat::unchanged().mode {
            file.mode = mode;
        }
        Ok(())
    }

    /// As `libr9` does it.
    fn replace(&mut self, path: &str, new: &str, mode: u32) -> Result<(), Reason> {
        self.finish(path)?;
        let name = split(path).1;
        match self.stat_now(path) {
            Err(err) if err.is_not_found() => return self.place_as(new, name, mode),
            stat => stat?,
        };
        let (place, beside) = (self.place(path).unwrap(), self.place(new).unwrap());
        if self.bound.iter().any(|(at, _)| *at == path) {
            return Err(command::ERR_BOUND.into());
        }
        let home = split(&beside).0;
        if split(&place).0 != home && !self.files.contains_key(&format!("{home}/{name}")) {
            return Err(command::ERR_ELSEWHERE.into());
        }
        let aside = format!("{path}.~old");
        self.rename(path, split(&aside).1)?;
        if let Err(err) = self.place_as(new, name, mode) {
            let _ = self.rename(&aside, name);
            return Err(err);
        }
        let _ = self.remove(&aside);
        Ok(())
    }

    fn remove(&mut self, path: &str) -> Result<(), Reason> {
        self.act("remove", path)?;
        let place = self.place(path).ok_or("file does not exist")?;
        self.files.remove(&place);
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
        if self.session.editor.name(id).is_err() {
            return is_end;
        }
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
    assert_eq!(
        user.disk.done,
        [
            "check /d/f",
            "create /d/f.~0.1",
            "write /d/f.~0.1",
            "mode /d/f.~0.1",
            "rename /d/f",
            "rename /d/f.~0.1",
            "mark /d/f.~0.1",
            "remove /d/f.~old"
        ]
    );
    user.edit(id, "newer\n");
    user.run(id, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("newer\n", ""));
    assert_eq!(user.disk.files.len(), 1);
    user.session.editor.desk.pane_mut(TextId::Body(id)).unwrap().undo(false);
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
        ("write /d/f.~0.1", "file system full"),
        ("rename /d/f.~0.1", "disk error"),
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
    for fault in ["create /d/f.~0.1", "write /d/f.~0.1", "rename /d/f", "rename /d/f.~0.1"] {
        let (mut user, id) = User::with_file("old\n");
        user.edit(id, "new\n");
        user.disk.faults = vec![(fault, "permission denied")];
        user.run(id, "Put");
        assert_eq!(user.errors("/d"), "/d/f: written in place: permission denied\n");
        assert_eq!((user.disk.said("/d/f").as_str(), user.is_unsaved(id)), ("new\n", false));
        assert_eq!(user.disk.files.len(), 1);
    }
}

/// A path that leads to a file elsewhere goes on doing so.
#[test]
fn a_bound_file_is_written_where_it_is() {
    let mut user = User::new(&[("/d/f", ""), ("/e/g", "old\n")]);
    user.disk.bound = vec![("/d/f", user.disk.files["/e/g"].id)];
    let id = user.open("f");
    for text in ["new\n", "newer\n"] {
        user.edit(id, text);
        user.run(id, "Put");
        assert_eq!(user.errors("/d"), "/d/f: written in place: another file is bound there\n");
        assert_eq!(user.disk.said("/d/f") + &user.disk.said("/e/g"), text);
        assert!(!user.is_unsaved(id) && user.disk.files.len() == 2);
    }
}

/// With directories bound together a file stays in its own, though all are on one device.
#[test]
fn a_file_stays_in_its_directory() {
    for (dirs, home) in [(["/d", "/e"], "/d/f"), (["/e", "/d"], "/d/f"), (["/d", "/e"], "/e/f")] {
        let mut user = User::new(&[(home, "old\n")]);
        user.disk.union = Some((dirs, "/e"));
        let id = user.open("f");
        user.edit(id, "new\n");
        user.run(id, "Put");
        let said = user.errors("/d");
        let is_moved = home == "/d/f";
        let why = "/d/f: written in place: new files go to another directory\n";
        assert_eq!(said, if is_moved { why } else { "" });
        assert_eq!((user.disk.said(home).as_str(), user.is_unsaved(id)), ("new\n", false));
        assert_eq!(user.disk.files.len(), 1);
    }
}

/// A file that hides one of its name, where new files go, is written too.
#[test]
fn a_file_that_hides_another_is_written_in_place() {
    let mut user = User::new(&[("/d/f", "old\n"), ("/e/f", "hidden\n")]);
    user.disk.union = Some((["/d", "/e"], "/e"));
    let id = user.open("f");
    user.edit(id, "new\n");
    user.run(id, "Put");
    assert_eq!(user.errors("/d"), "/d/f: written in place: file already exists\n");
    assert_eq!(user.disk.said("/d/f") + &user.disk.said("/e/f"), "new\nhidden\n");
    assert!(!user.is_unsaved(id) && user.disk.files.len() == 2);
}

#[test]
fn a_write_in_place_that_breaks_off_leaves_the_text_unsaved() {
    let (mut user, id) = User::with_file("old\n");
    user.disk.faults =
        vec![("write /d/f.~0.1", "permission denied"), ("write /d/f", "file system full")];
    user.run(id, "Put");
    assert_eq!(
        user.errors("/d"),
        "/d/f: file system full; the file is damaged, and the whole text is only in the window\n"
    );
    assert!(user.is_unsaved(id));
    user.disk.faults.clear();
    user.run(id, "Put");
    assert_eq!((user.disk.said("/d/f").as_str(), user.errors("/d").as_str()), ("old\n", ""));
}

const NEW: &str = "a new text that is longer\n";

/// Have each step of a `Put` of [`NEW`] fail in turn, on the disk that `make` gives, where the
/// file has `old\n`, and look at what is there then.
fn at_each_step(
    make: impl Fn() -> (User, WindowId),
    why: &'static str,
    is_lasting: bool,
    look: impl Fn(User, WindowId, &str),
) {
    for at in 1.. {
        let (mut user, id) = make();
        user.edit(id, NEW);
        user.disk.steps = 0;
        user.disk.trouble = Some(Trouble { at, why, is_lasting });
        user.run(id, "Put");
        if user.disk.steps < at {
            assert!(at > 8);
            return;
        }
        user.disk.trouble = None;
        let case = format!("{why} {is_lasting} {at} {:?}", user.disk.done);
        look(user, id, &case);
    }
}

/// The file `/d/f`, where `faults` keep it from being replaced.
fn with_faults(faults: &[(&'static str, &'static str)]) -> (User, WindowId) {
    let (mut user, id) = User::with_file("old\n");
    user.disk.file("/d/f").unwrap().mode = 0o600;
    user.disk.faults = faults.to_vec();
    (user, id)
}

const NO_NEW: &[(&str, &str)] = &[("create /d/f.~0.1", "permission denied")];
const NO_RENAME: &[(&str, &str)] = &[("rename /d/f", "permission denied")];

/// Whatever step of a `Put` fails, alone or with all changes after it, the old or the new text is
/// whole in a file that the message names, or the message says that only the window has it.  A new
/// file that couldn't be removed stays.
#[test]
fn no_step_that_fails_loses_a_text() {
    let cases = ["disk error", "permission denied"].map(|why| [(why, false), (why, true)]);
    let looks = |mut user: User, id, case: &str, why| {
        let said = user.errors("/d");
        let has = |path: &str, text: &str| {
            user.disk.files.contains_key(path) && user.disk.said(path) == text
        };
        if !user.is_unsaved(id) {
            assert!(has("/d/f", NEW), "{case}");
            assert_eq!(user.disk.files["/d/f"].mode, 0o600, "{case}");
        } else {
            assert!(said.contains(why) && said.starts_with("/d/f: "), "{case} {said}");
            let is_named = |path, text| has(path, text) && said.contains(path);
            let is_new_named = is_named("/d/f.~0.1", NEW);
            let is_aside = is_named("/d/f.~old", "old\n") && is_new_named;
            let is_damaged = said.contains("damaged");
            let is_told = is_new_named || said.contains("only in the window");
            let is_whole = has("/d/f", "old\n") || has("/d/f", NEW);
            assert!(is_whole || is_aside || is_damaged && is_told, "{case} {said}");
            assert!(!is_damaged || !has("/d/f", "old\n"), "{case} {said}");
        }
        let left = usize::from(user.disk.files.contains_key("/d/f.~0.1"));
        user.run(id, "Put");
        user.run(id, "Put");
        assert_eq!(user.disk.said("/d/f"), NEW, "{case}");
        assert!(!user.is_unsaved(id) && user.disk.files.len() == 1 + left, "{case}");
    };
    for faults in [&[], NO_NEW, NO_RENAME] {
        for (why, is_lasting) in cases.into_iter().flatten() {
            let look = |user: User, id, case: &str| looks(user, id, case, why);
            at_each_step(|| with_faults(faults), why, is_lasting, look);
        }
    }
}

/// When acme is killed after any step, or in the middle of a write, the old or the new text is
/// whole in some file that `diskfs -r` doesn't remove, as it does a new one with the mark.  Only
/// where no new file can be made is there none for a moment.
#[test]
fn no_kill_loses_both_texts() {
    let is_there = |mut user: User, _, case: &str| {
        user.disk.settle();
        let mut texts = user.disk.files.values().map(|file| &file.bytes[..]);
        assert!(texts.any(|text| text == b"old\n" || text == NEW.as_bytes()), "{case}");
    };
    for faults in [&[], NO_RENAME] {
        at_each_step(|| with_faults(faults), "killed", true, is_there);
    }
    let bound = || {
        let mut user = User::new(&[("/d/f", ""), ("/e/g", "old\n")]);
        user.disk.bound = vec![("/d/f", user.disk.files["/e/g"].id)];
        let id = user.open("f");
        (user, id)
    };
    at_each_step(bound, "killed", true, is_there);
    for hidden in [&[][..], &[("/e/f", "hidden\n")]] {
        let union = || {
            let mut user = User::new(&[&[("/d/f", "old\n")][..], hidden].concat());
            user.disk.union = Some((["/d", "/e"], "/e"));
            let id = user.open("f");
            (user, id)
        };
        at_each_step(union, "killed", true, is_there);
    }
}

/// When the new file has its name but the server says that the mark can't be taken off, or that the
/// name isn't on its disk, that is tried once more, and told of if it fails again.
#[test]
fn a_save_that_ends_in_an_error_is_tried_once_more() {
    let put = |faults: &[(&'static str, &'static str)]| {
        let (mut user, id) = with_faults(faults);
        user.disk.file("/d/f").unwrap().mode = 0o644;
        user.edit(id, NEW);
        user.run(id, "Put");
        assert_eq!(user.disk.said("/d/f"), NEW);
        (user.disk.files["/d/f"].mode, user.errors("/d"))
    };
    let mark = ("mark /d/f.~0.1", "disk error");
    assert_eq!(put(&[mark]), (0o644, String::new()));
    let (mode, said) = put(&[mark, ("mode /d/f", "still no")]);
    assert_eq!(
        (mode, &said[..]),
        (DMTMP | 0o644, "/d/f: still no; the new text may not be on the disk yet\n")
    );
}

/// The text of a file that isn't there yet is in some file after a kill, from when it was whole.
#[test]
fn no_kill_loses_a_new_file() {
    let make = || {
        let mut user = User::new(&[]);
        let id = user.open("f");
        (user, id)
    };
    let look = |mut user: User, _, case: &str| {
        let is_whole =
            |user: &User| user.disk.files.values().any(|file| file.bytes == NEW.as_bytes());
        let was_whole = is_whole(&user);
        user.disk.settle();
        assert_eq!(is_whole(&user), was_whole, "{case}");
    };
    at_each_step(make, "killed", true, look);
}

/// The new file has the mark while it is written.  When that can't be taken off, nothing is written
/// in place, and where both files are left the message says that the new one won't stay.
#[test]
fn a_mark_that_stays_is_told_of() {
    let (mut user, id) = with_faults(NO_RENAME);
    user.disk.faults.push(("mode /d/f.~0.1", "disk error"));
    user.disk.faults.push(("remove /d/f.~0.1", "disk error"));
    user.disk.file("/d/f").unwrap().mode = 0o644;
    user.edit(id, NEW);
    user.run(id, "Put");
    assert_eq!(user.disk.files["/d/f.~0.1"].mode, DMTMP | 0o644);
    assert_eq!(user.disk.said("/d/f"), "old\n");
    let (mut user, id) = with_faults(&[
        ("rename /d/f.~0.1", "disk error"),
        ("rename /d/f.~old", "no"),
        ("mode /d/f.~0.1", "no"),
    ]);
    user.disk.file("/d/f").unwrap().mode = 0o644;
    user.edit(id, NEW);
    user.run(id, "Put");
    let said = user.errors("/d");
    assert!(said.ends_with("new one /d/f.~0.1, until the machine starts again\n"), "{said}");
}

#[test]
fn a_file_without_its_name_is_told_of_and_gets_it_back() {
    let (mut user, id) = User::with_file("old\n");
    user.edit(id, "new\n");
    user.disk.faults = vec![("rename /d/f.~0.1", "disk error"), ("rename /d/f.~old", "no")];
    user.run(id, "Put");
    assert_eq!(
        user.errors("/d"),
        "/d/f: disk error; if there is no such file now, the old one is /d/f.~old and the new one \
         /d/f.~0.1\n"
    );
    assert_eq!(user.disk.said("/d/f.~old") + &user.disk.said("/d/f.~0.1"), "old\nnew\n");
    assert_eq!(user.disk.files["/d/f.~0.1"].mode, 0o644);
    assert!(user.is_unsaved(id));
    user.disk.faults.clear();
    user.open("f");
    user.run(id, "Get");
    assert_eq!(user.errors("/d"), "/d/f: changes are not saved\n");
    user.run(id, "Get");
    assert_eq!((user.body(id).as_str(), user.disk.said("/d/f").as_str()), ("old\n", "old\n"));
}

/// What somebody else writes while the new file is written is seen, also when there was no file.
#[test]
fn a_change_during_a_put_is_not_written_over() {
    for (old, why) in [("old\n", "it has changed"), ("", "there is such a file")] {
        let mut user = User::new(&[]);
        if !old.is_empty() {
            user.disk.put("/d/f", 0o644, old.as_bytes());
        }
        let id = user.open("f");
        user.edit(id, "mine\n");
        user.disk.meddler = Some(("/d/f", b"theirs\n"));
        user.run(id, "Put");
        assert_eq!(user.errors("/d"), format!("/d/f: not written, as {why}; Put again to do so\n"));
        assert_eq!((user.disk.said("/d/f").as_str(), user.disk.files.len()), ("theirs\n", 1));
        assert!(user.is_unsaved(id));
        user.run(id, "Put");
        assert_eq!((user.disk.said("/d/f").as_str(), user.is_unsaved(id)), ("mine\n", false));
    }
}

/// Whatever the name in the tag is at that moment.
#[test]
fn a_changed_text_is_unsaved_under_any_name() {
    for name in ["/d/", "+Errors", "/d/+Errors", "", "g"] {
        for command in ["Exit", "Del"] {
            let (mut user, id) = User::with_file("old\n");
            user.edit(id, "new\n");
            user.session.editor.set_name(id, name.as_bytes()).unwrap();
            assert!(!user.run(id, command), "{name}");
            assert!(user.is_unsaved(id) && user.body(id) == "new\n", "{name}");
            assert_eq!(user.names().len(), 2, "{name}");
        }
    }
    let mut user = User::new(&[("/d/", ""), ("/d/+Errors", "kept\n")]);
    let id = user.open("+Errors");
    user.edit(id, "new\n");
    assert!(user.is_unsaved(id));
    user.run(id, "ls");
    assert_eq!(user.body(id), "new\n");
    let mut user = User::new(&[("/d/", "")]);
    let id = user.open(".");
    user.edit(id, "new\n");
    assert!(!user.is_unsaved(id));
}

/// What was a directory or messages is a text once it has the name of one.
#[test]
fn a_new_name_makes_a_text_of_what_was_none() {
    for from in ["/d/", "/d/+Errors", "+Errors"] {
        let mut user = User::new(&[("/d/", "")]);
        let editor = &mut user.session.editor;
        let id = editor.open(from.as_bytes(), vec![], crate::Side::Active).unwrap();
        editor.set_name(id, b"/d/notes").unwrap();
        user.edit(id, "text\n");
        assert!(user.is_unsaved(id) && user.text(TextId::Tag(id)).contains("Put"), "{from}");
        assert!(!user.run(id, "Exit"), "{from}");
    }
}

#[test]
fn a_text_can_be_put_under_a_new_name() {
    let (mut user, id) = User::with_file("old\n");
    assert!(!user.text(TextId::Tag(id)).contains("Put"));
    user.session.editor.set_name(id, b"/d/g").unwrap();
    assert!(user.text(TextId::Tag(id)).contains("Put"));
    user.sweep_word(TextId::Tag(id), "Put");
    assert_eq!((user.disk.said("/d/g").as_str(), user.errors("/d").as_str()), ("old\n", ""));
    assert!(!user.text(TextId::Tag(id)).contains("Put"));
}

#[test]
fn a_device_is_not_read() {
    let (mut user, id) = User::with_file("d\n");
    user.disk.put("/d/d", 0o644, b"");
    user.disk.device = Some(b'c');
    user.sweep(TextId::Body(id), 4);
    assert_eq!(user.errors("/d"), "/d/d: is a device, and only files can be opened\n");
    assert_eq!((user.disk.done.len(), user.names().len()), (0, 1));
}

/// What takes long is told of before it starts, and no longer than it takes.
#[test]
fn a_large_file_is_told_of_before_it_is_read_or_written() {
    let large = "line\n".repeat(40_000);
    let (mut user, id) = User::with_file(&large);
    user.run(id, "Get");
    user.run(id, "Put");
    let start = ["Get", "read /d/f", "check /d/f", "Put", "create /d/f.~0.1"];
    assert_eq!(user.disk.done[..start.len()], start);
    assert!(user.session.editor.desk.notice.is_none());
}

#[test]
fn a_directory_that_has_no_memory_is_an_error() {
    for limit in 0.. {
        let result = with_allocations(limit, || {
            let mut listing = crate::session::Listing::default();
            for (name, is_dir) in [("b", true), ("c", false), ("a", false), ("b", false)] {
                listing.add(name, is_dir)?;
            }
            listing.text()
        });
        match result {
            Ok(text) => return assert_eq!(text, b"a\nb/\nc\n"),
            Err(why) => assert_eq!(why, "out of memory"),
        }
    }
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
    user.session.editor.desk.pane_mut(TextId::Body(id)).unwrap().undo(false);
    assert_eq!((user.body(id).as_str(), user.is_unsaved(id)), ("mine\n", true));
    user.session.editor.desk.pane_mut(TextId::Body(id)).unwrap().undo(true);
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
fn new_opens_files() {
    let (mut user, id) = User::with_file("");
    user.disk.put("/d/a", 0o644, b"a\n");
    user.run(id, "New a b");
    let mut names = user.names();
    names.sort_unstable();
    assert_eq!(names, ["/d/a", "/d/b", "/d/f"]);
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
