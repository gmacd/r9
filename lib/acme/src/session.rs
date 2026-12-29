//! The editor with its files: what the commands do that need some, and what is said.
//!
//! A program gives a [`Session`] the messages of the mouse and the keys, and its files as a
//! [`Files`].  Each call returns when all that the message asked for is done.
//!
//! # Commands
//!
//! | Command | What |
//! |---|---|
//! | `Get [file]` | the window has what is in its file now, or in another, and keeps its name |
//! | `Put [file]` | its file is written, or another |
//! | `Putall` | every window with changes whose file is there |
//! | `New file ...` | a window for each |
//! | `Exit` | the program is to end |
//!
//! They are for the window whose tag or body they are in, or in another tag for the one where
//! something was selected or typed last.  A name that button 3 points at is opened if there
//! is such a file.  A file that isn't there can be opened by its name: the window is empty, and
//! `Put` makes it.  One that is open already is brought into sight, and not opened again.
//!
//! Messages go to the window `+Errors` in the directory of the window that they are about.
//!
//! # Saving
//!
//! `Put` writes a new file beside the old, which then takes its place, so that the old one is
//! whole until the new one is.  Where the server of the file has no way to do so, the file is
//! written in place, and a message says so.  All other errors leave the old file as it is.
//!
//! A file is only written over when it is as this window read or wrote it last.  Any other
//! needs a second `Put`, and a third if it has changed again in between.
//!
//! Only a `Put` to the name that the window has makes the text saved, and only a `Get` from
//! there.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;

use command::{Error as Reason, OwnedStat};
use input::{Key, Pointer};

use crate::editor::{Editor, Error, Piece, Side, Task, TextId, WindowId};
use crate::names;

/// The permissions of a new file.
const NEW_MODE: u32 = 0o666;

/// The bits of a mode that are permissions.
const PERMISSIONS: u32 = 0o777;

/// What the name of a new file has at its end until it takes the place of the old.
const BESIDE: &str = ".~new";

/// The errors of a server that can't put a file in the place of another, or of a directory
/// that takes no new ones.  A full or broken disk has others, and there a write in place could
/// lose both texts.
const REFUSALS: [&str; 6] = [
    ELSEWHERE,
    "permission denied",
    "unsupported",
    "mounted directory forbids creation",
    "is a mount point",
    "name too long",
];

/// The error for a new file that isn't where the old one is, as in a directory that has several
/// bound to it.
const ELSEWHERE: &str = "new files go to another directory";

/// The files, as the system calls reach them by their paths.
pub trait Files {
    fn stat(&mut self, path: &str) -> Result<OwnedStat, Reason>;
    fn read(&mut self, path: &str) -> Result<Vec<u8>, Reason>;
    /// What is in a directory, in any order.
    fn list(&mut self, path: &str) -> Result<Vec<OwnedStat>, Reason>;
    /// Find out whether a file that is there may be written.
    fn check_writable(&mut self, path: &str) -> Result<(), Reason>;
    /// Make a file with these permissions, or empty the one that is there, and write the
    /// pieces to it, one after the other.
    fn write(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Reason>;
    fn set_mode(&mut self, path: &str, mode: u32) -> Result<(), Reason>;
    /// Put the file `new` in the place of `path`, both in one directory.
    fn replace(&mut self, path: &str, new: &str) -> Result<(), Reason>;
    fn remove(&mut self, path: &str) -> Result<(), Reason>;
}

/// What differs between two states of a file.
#[derive(PartialEq)]
struct Version {
    ty: u16,
    dev: u32,
    qid: (u64, u32),
    length: u64,
    mtime: u32,
}

impl Version {
    fn of(stat: &OwnedStat) -> Version {
        let OwnedStat { ty, dev, qid, length, mtime, .. } = *stat;
        Version { ty, dev, qid: (qid.path, qid.version), length, mtime }
    }
}

/// A file as a window may write over it: as it was read or written there last, or as it was
/// when the user was told that it is another.
struct Known {
    window: WindowId,
    path: String,
    version: Version,
}

/// What could not be done, and why.
struct Fault {
    what: String,
    why: Reason,
}

/// The fault of something with `what`.
fn with<E: Into<Reason>>(what: &str) -> impl FnOnce(E) -> Fault {
    move |why| Fault { what: what.into(), why: why.into() }
}

/// How a file was saved.
enum Saved {
    Replaced,
    /// It was written in place, for want of a way to replace it.
    InPlace(Reason),
}

/// The editor, and what it knows of the files in it.
pub struct Session {
    pub editor: Editor,
    /// The directory that the program was started in.
    dir: String,
    known: Vec<Known>,
    /// Whether the last event had no memory, which is said only once.
    is_short: bool,
}

impl Session {
    pub fn new(editor: Editor, dir: String) -> Session {
        Session { editor, dir, known: Vec::new(), is_short: false }
    }

    /// Take a message of the mouse, and return whether the program is to end.
    pub fn mouse(&mut self, message: Pointer, files: &mut impl Files) -> bool {
        let result = self.editor.mouse(message);
        match self.heed(result).flatten() {
            Some(Task::Run { command, argument }) => self.run(&command, argument.as_ref(), files),
            Some(Task::Look { wanted, .. }) => {
                self.look(&wanted, files);
                false
            }
            None => false,
        }
    }

    /// Take a message of the keyboard.
    pub fn key(&mut self, key: Key) {
        let result = self.editor.key(key);
        self.heed(result);
    }

    /// Repeat what is held, as [`Editor::tick`] does.
    pub fn tick(&mut self) {
        let result = self.editor.tick();
        self.heed(result);
    }

    /// Say why an event was not done.
    pub(crate) fn heed<T>(&mut self, result: Result<T, Error>) -> Option<T> {
        let is_told = self.is_short;
        self.is_short = matches!(result, Err(Error::NoMemory));
        match result {
            Ok(done) => return Some(done),
            Err(Error::Unsaved(id)) => self.say_unsaved(id),
            Err(Error::UnsavedIn(id)) => {
                let windows = self.editor.unsaved_in(id).map(Vec::from_iter);
                windows.into_iter().flatten().for_each(|id| self.say_unsaved(id));
            }
            Err(_) if is_told && self.is_short => (),
            Err(error) => self.say(&self.dir.clone(), &format!("{error}\n")),
        }
        None
    }

    /// Open what is called `name` in the directory that the program was started in.
    pub fn open(&mut self, name: &str, files: &mut impl Files) {
        let dir = self.dir.clone();
        self.open_in(&dir, name.as_bytes(), files);
    }

    fn open_in(&mut self, dir: &str, name: &[u8], files: &mut impl Files) {
        let path = names::resolve(dir, name).map_err(with(&String::from_utf8_lossy(name)));
        let result = path.and_then(|path| self.show(&path, files));
        self.report(dir, result);
    }

    /// Run a command, and return whether the program is to end.
    fn run(&mut self, command: &Piece, argument: Option<&Piece>, files: &mut impl Files) -> bool {
        let mut words = command.bytes.split(u8::is_ascii_whitespace).filter(|w| !w.is_empty());
        let Some(name) = words.next() else { return false };
        let argument = argument.map(|piece| piece.bytes.trim_ascii());
        let mut arguments = words.chain(argument);
        let dir = self.directory(command.text);
        let window = command.text.window().or(self.editor.last().and_then(TextId::window));
        let result = match (name, window) {
            (b"Exit", _) => return self.exit(),
            (b"New", _) => {
                arguments.for_each(|name| self.open_in(&dir, name, files));
                Ok(())
            }
            (b"Putall", _) => {
                self.put_all(files);
                Ok(())
            }
            (b"Get", Some(id)) => self.get(id, &dir, arguments.next(), files),
            (b"Put", Some(id)) => self.put(id, &dir, arguments.next(), files),
            (b"Get" | b"Put", None) => Err(with(&String::from_utf8_lossy(name))("no window")),
            _ => Err(with(&String::from_utf8_lossy(name))("unknown command")),
        };
        self.report(&dir, result);
        false
    }

    /// Open the file that button 3 points at, if there is one.
    fn look(&mut self, wanted: &Piece, files: &mut impl Files) {
        let dir = self.directory(wanted.text);
        let Ok(path) = names::resolve(&dir, wanted.bytes.trim_ascii()) else { return };
        if files.stat(&path).is_ok() {
            let result = self.show(&path, files);
            self.report(&dir, result);
        }
    }

    /// Whether the program can end.  Changes that would be lost are told of once.
    fn exit(&mut self) -> bool {
        let mut is_end = true;
        for id in self.windows() {
            if self.editor.check_saved(id).is_err() {
                self.say_unsaved(id);
                is_end = false;
            }
        }
        is_end
    }

    /// The directory that names in a text are relative to.
    fn directory(&mut self, text: TextId) -> String {
        let name = text.window().and_then(|id| self.editor.name(id).ok());
        let dir = name.and_then(names::directory);
        dir.and_then(|dir| names::resolve(&self.dir, dir).ok()).unwrap_or_else(|| self.dir.clone())
    }

    /// The path that a window's name stands for.
    fn path(&mut self, id: WindowId) -> Result<String, Reason> {
        names::resolve(&self.dir, self.editor.name(id)?)
    }

    fn windows(&self) -> Vec<WindowId> {
        self.editor.windows().collect()
    }

    /// Bring the window of the file `path` into sight, or open one.
    fn show(&mut self, path: &str, files: &mut impl Files) -> Result<(), Fault> {
        for id in self.windows() {
            if self.path(id).is_ok_and(|held| held == path) {
                return self.editor.reveal(id).map_err(with(path));
            }
        }
        let stat = stat(path, files).map_err(with(path))?;
        let bytes = stat.as_ref().map_or(Ok(Vec::new()), |stat| load(path, stat, files));
        let bytes = bytes.map_err(with(path))?;
        let name = name(path, stat.as_ref());
        let id = self.editor.open(name.as_bytes(), bytes, Side::Active).map_err(with(path))?;
        if let Some(stat) = &stat {
            self.know(id, path, stat);
        }
        Ok(())
    }

    fn get(
        &mut self,
        id: WindowId,
        dir: &str,
        from: Option<&[u8]>,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let own = self.path(id);
        let path = from.map_or_else(|| own.clone(), |from| names::resolve(dir, from));
        let path = path.map_err(with("Get"))?;
        self.editor.check_saved(id).map_err(with(&path))?;
        let stat = files.stat(&path).map_err(with(&path))?;
        let bytes = load(&path, &stat, files).map_err(with(&path))?;
        self.put_in(id, &bytes).map_err(with(&path))?;
        let is_own = own.is_ok_and(|own| own == path);
        let mark = self.editor.mark(id).map_err(with(&path))?;
        self.editor.mark_saved(id, is_own.then_some(mark)).map_err(with(&path))?;
        self.know(id, &path, &stat);
        let name = name(&path, Some(&stat));
        if from.is_none() && self.editor.name(id) != Ok(name.as_bytes()) {
            self.editor.set_name(id, name.as_bytes()).map_err(with(&path))?;
        }
        Ok(())
    }

    /// Have `bytes` be the body of a window, by one change of the lines that differ.
    fn put_in(&mut self, id: WindowId, bytes: &[u8]) -> Result<(), Reason> {
        let body = TextId::Body(id);
        let text = self.editor.text(body)?;
        let (old, new) = difference(text.slices(0..text.len()), bytes);
        self.editor.end_group(body)?;
        if old.is_empty() && new.is_empty() {
            return Ok(());
        }
        self.editor.change(body, old, &bytes[new])?;
        Ok(())
    }

    fn put(
        &mut self,
        id: WindowId,
        dir: &str,
        to: Option<&[u8]>,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let own = self.path(id);
        let path = to.map_or_else(|| own.clone(), |to| names::resolve(dir, to));
        let path = path.map_err(with("Put"))?;
        let old = stat(&path, files).map_err(with(&path))?;
        if let Some(old) = &old {
            if old.is_dir() {
                return Err(with(&path)("is a directory"));
            }
            files.check_writable(&path).map_err(with(&path))?;
            self.check_known(id, &path, old).map_err(with(&path))?;
        }
        let is_own = own.is_ok_and(|own| own == path);
        let mark = self.editor.mark(id).map_err(with(&path))?;
        let text = self.editor.text(TextId::Body(id)).map_err(with(&path))?;
        let result = save(&path, old.as_ref(), text.slices(0..text.len()), files);
        if matches!(result, Err((_, false))) {
            return result.map(drop).map_err(|(why, _)| with(&path)(why));
        }
        if let Ok(stat) = files.stat(&path) {
            self.know(id, &path, &stat);
        }
        if is_own {
            let mark = result.is_ok().then_some(mark);
            self.editor.mark_saved(id, mark).map_err(with(&path))?;
        }
        if let Saved::InPlace(why) = result.map_err(|(why, _)| with(&path)(why))? {
            self.say(dir, &format!("{path}: written in place: {why}\n"));
        }
        Ok(())
    }

    fn put_all(&mut self, files: &mut impl Files) {
        for id in self.windows() {
            let is_unsaved = self.editor.is_unsaved(id) == Ok(true);
            let path = self.path(id).ok().filter(|_| is_unsaved);
            if path.is_some_and(|path| files.stat(&path).is_ok_and(|stat| !stat.is_dir())) {
                let dir = self.directory(TextId::Body(id));
                let result = self.put(id, &dir, None, files);
                self.report(&dir, result);
            }
        }
    }

    /// Find out whether a window may write over the file `path`.  It is an error, but only once,
    /// when that is not as the window knows it.
    fn check_known(&mut self, id: WindowId, path: &str, now: &OwnedStat) -> Result<(), Reason> {
        let known = self.known.iter().find(|known| known.window == id && known.path == path);
        let why = match known {
            Some(known) if known.version == Version::of(now) => return Ok(()),
            Some(_) => "not written, as it has changed; Put again to do so",
            None => "not written, as there is such a file; Put again to do so",
        };
        self.know(id, path, now);
        Err(why.into())
    }

    /// Take it that a window may write over the file `path` as it is.
    fn know(&mut self, id: WindowId, path: &str, stat: &OwnedStat) {
        let Session { editor, known, .. } = self;
        known.retain(|known| {
            let is_there = editor.windows().any(|other| other == known.window);
            is_there && (known.window != id || known.path != path)
        });
        known.push(Known { window: id, path: path.into(), version: Version::of(stat) });
    }

    fn report(&mut self, dir: &str, result: Result<(), Fault>) {
        if let Err(Fault { what, why }) = result {
            self.say(dir, &format!("{what}: {why}\n"));
        }
    }

    fn say_unsaved(&mut self, id: WindowId) {
        let dir = self.directory(TextId::Body(id));
        let name = self.editor.name(id).unwrap_or_default();
        let name = if name.is_empty() { "a window without a name" } else { &lossy(name) };
        self.say(&dir, &format!("{name}: {}\n", Error::Unsaved(id)));
    }

    /// Put `text` at the end of the window for messages of the directory `dir`.  Without memory
    /// for that nothing can be said.
    pub fn say(&mut self, dir: &str, text: &str) {
        let name = names::of_directory(dir) + names::ERRORS;
        let mut windows = self.windows().into_iter();
        let held = windows.find(|&id| self.editor.name(id) == Ok(name.as_bytes()));
        let id = match held {
            Some(id) => self.editor.reveal(id).map(|()| id),
            None => self.editor.open(name.as_bytes(), Vec::new(), Side::Right),
        };
        let _ = id.and_then(|id| {
            let body = TextId::Body(id);
            let end = self.editor.text(body)?.len();
            self.editor.change(body, end..end, text.as_bytes())
        });
    }
}

/// The stat of the file `path`, or `None` when there is none.
fn stat(path: &str, files: &mut impl Files) -> Result<Option<OwnedStat>, Reason> {
    match files.stat(path) {
        Err(err) if err.is_not_found() => Ok(None),
        stat => stat.map(Some),
    }
}

fn lossy(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}

/// The name of a window for the file `path`.
fn name(path: &str, stat: Option<&OwnedStat>) -> String {
    if stat.is_some_and(OwnedStat::is_dir) { names::of_directory(path) } else { path.into() }
}

/// What a window for the file `path` has in its body.
fn load(path: &str, stat: &OwnedStat, files: &mut impl Files) -> Result<Vec<u8>, Reason> {
    if stat.is_dir() { Ok(listing(files.list(path)?)) } else { files.read(path) }
}

/// The names in a directory, sorted and one on a line, those of directories with a `/`.  One
/// that is there twice, as in directories bound together, is the name of the first.
fn listing(mut entries: Vec<OwnedStat>) -> Vec<u8> {
    entries.sort_by(OwnedStat::by_name);
    entries.dedup_by(|next, held| next.name == held.name);
    let mut text = Vec::new();
    for entry in &entries {
        text.extend_from_slice(entry.name.as_bytes());
        text.extend_from_slice(if entry.is_dir() { b"/\n" } else { b"\n" });
    }
    text
}

/// Where a text and `new` differ, in each: whole lines, but for a last one without a newline.
pub(crate) fn difference(old: [&[u8]; 2], new: &[u8]) -> (Range<usize>, Range<usize>) {
    let len = old[0].len() + old[1].len();
    let old = || old[0].iter().chain(old[1]);
    let same = old().zip(new).take_while(|(old, new)| old == new).count();
    if same == len && same == new.len() {
        return (len..len, len..len);
    }
    let before = new[..same].iter().rposition(|&b| b == b'\n').map_or(0, |at| at + 1);
    let pairs = old().rev().zip(new.iter().rev()).take(len.min(new.len()) - before);
    let same = pairs.take_while(|(old, new)| old == new).count();
    let after = &new[new.len() - same..];
    let after = after.iter().position(|&b| b == b'\n').map_or(0, |at| after.len() - at - 1);
    (before..len - after, before..new.len() - after)
}

/// Save a text as the file `path`, which was `old`.  An error comes with whether the file is
/// changed.
fn save(
    path: &str,
    old: Option<&OwnedStat>,
    text: [&[u8]; 2],
    files: &mut impl Files,
) -> Result<Saved, (Reason, bool)> {
    let mode = old.map_or(NEW_MODE, |old| old.mode & PERMISSIONS);
    let new = format!("{path}{BESIDE}");
    let replaced = files.write(&new, mode, text).and_then(|()| {
        if let Some(old) = old {
            let made = files.stat(&new)?;
            if (made.ty, made.dev) != (old.ty, old.dev) {
                return Err(ELSEWHERE.into());
            }
            if made.mode != old.mode {
                files.set_mode(&new, old.mode)?;
            }
        }
        files.replace(path, &new)
    });
    let Err(why) = replaced else { return Ok(Saved::Replaced) };
    let _ = files.remove(&new);
    if !REFUSALS.contains(&why.as_str()) {
        return Err((why, false));
    }
    files.write(path, mode, text).map_err(|why| (why, true))?;
    Ok(Saved::InPlace(why))
}
