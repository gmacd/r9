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
//! | `Look [text]` | the text, or else the selection, is found in the body, as [`find`] says |
//! | `Edit command` | the command, one of `sam`'s, is done on the body, as [`edit`] says |
//! | `Kill [name ...]` | the running commands with these names end, or all |
//! | `Exit` | the program is to end |
//!
//! They are for the window whose tag or body they are in, or in another tag for the one where
//! something was selected or typed last.  [`find`] says what button 3 does.
//! A file that isn't there can be opened by its name: the window is empty, and `Put` makes it.
//! One that is open already is brought into sight, and not opened again.
//! Any other text that button 2 points at is a program to run, as [`commands`](crate::commands)
//! says: the session asks for that by [`Session::next_action`], and is told what becomes of it by
//! [`Session::take_report`].
//!
//! Messages go to the window `+Errors` in the directory of the window that they are about.
//!
//! # Saving
//!
//! `Put` writes a new file beside the old, which then takes its place, so that the old one is
//! whole until the new one is.  Where that can't be done, as the server doesn't let it or the
//! path is bound to a file elsewhere, the file is written in place, and a message says so.
//! What can go wrong, and what is there then:
//!
//! - Most errors leave the old file as it is.
//! - A write in place that breaks off leaves a damaged file.  The whole text is in the new file,
//!   which goes only when that write has succeeded, or, where none could be made, only in the
//!   window: a loss of power would then lose both.
//! - The new file takes the place of the old one in two steps.  If the second fails, and what
//!   takes back the first does too, no file has the name: the old one has [`ASIDE`] at the end of
//!   its name and the new one [`BESIDE`].  The next `Put` or `Get` tries to give the old one its
//!   name back.
//!
//! The message says which of them it is, and the text counts as unsaved.
//!
//! A file is only written over when it is as this window read or wrote it last, which is looked
//! at before the new one is written and after that.  Any other needs a second `Put`, and a third
//! if it has changed again in between.
//!
//! Only a `Put` to the name that the window has makes the text saved, and only a `Get` from
//! there.
//!
//! # What takes long
//!
//! All of this is done before the next message is taken.  Before a file of [`LONG`] bytes or
//! more is read or written, a word on the screen says so.  A server that doesn't answer holds up
//! the whole editor, and is not told of.
//!
//! Only files are opened: to read a device, such as the console, would take what is meant for
//! others.  A mounted file can't be told from one that nothing comes from, such as the console of
//! a window: to open that takes what is typed there, until the program's patience ends.
//!
//! [`edit`]: crate::edit
//! [`find`]: crate::find

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;

use command::{ERR_BOUND, ERR_ELSEWHERE, ERR_NOMEM, Error as Reason, OwnedStat};
use edittext::Patterns;
use input::{Key, Pointer};

use crate::commands::Commands;
use crate::editor::{Editor, Error, Piece, Side, Task, TextId, Track, WindowId};
use crate::names;

/// The permissions of a new file.
const NEW_MODE: u32 = 0o666;

/// The bits of a mode that are permissions.
const PERMISSIONS: u32 = 0o777;

/// What the name of a new file has at its end until it takes the place of the old.
const BESIDE: &str = ".~new";

/// What the name of an old file has at its end while the new one takes its place.
const ASIDE: &str = ".~old";

/// What is said after an error in the middle of the only copy.
const DAMAGED: &str = "; the file is damaged, and the whole text is only in the window";

/// The bytes of a file that may take long to read or write.
const LONG: usize = 128 << 10;

/// The devices whose files are read as texts: what is mounted, the files of the kernel's own, the
/// environment and the processes.
const READABLE: [u8; 4] = *b"Mrep";

/// The errors for a file that can't take the place of another, or of a directory that takes no
/// new ones.  `file already exists` is said where the directory for new files, of several bound
/// together, has one that the old hides.  A full or broken disk has others, and there a write in place could lose both texts.
const REFUSALS: [&str; 8] = [
    ERR_BOUND,
    ERR_ELSEWHERE,
    "permission denied",
    "unsupported",
    "mounted directory forbids creation",
    "is a mount point",
    "name too long",
    "file already exists",
];

/// The files, as the system calls reach them by their paths.
pub trait Files {
    /// Show what has changed in the editor, before something that takes long.
    fn show(&mut self, editor: &mut Editor);
    /// Move the mouse to a point of the screen, if that can be done.
    fn point(&mut self, x: i32, y: i32);
    /// The time in milliseconds, from any start.
    fn now(&mut self) -> u64;
    fn stat(&mut self, path: &str) -> Result<OwnedStat, Reason>;
    fn read(&mut self, path: &str) -> Result<Vec<u8>, Reason>;
    /// Give `each` the name of everything in a directory, and whether it is one.
    fn list(
        &mut self,
        path: &str,
        each: &mut dyn FnMut(&str, bool) -> Result<(), Reason>,
    ) -> Result<(), Reason>;
    /// Find out whether a file that is there may be written.
    fn check_writable(&mut self, path: &str) -> Result<(), Reason>;
    /// Make a file with these permissions, or empty the one that is there, and write the
    /// pieces to it, one after the other.
    fn write(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Reason>;
    fn set_mode(&mut self, path: &str, mode: u32) -> Result<(), Reason>;
    /// Put the file `new` in the place of `path`, both in one directory.  It is [`ERR_BOUND`] or
    /// [`ERR_ELSEWHERE`], and nothing is changed, when their paths don't lead there.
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
pub(crate) struct Fault {
    pub what: String,
    pub why: Reason,
    /// What is said after that.
    pub end: &'static str,
}

/// The fault of something with `what`.
pub(crate) fn with<E: Into<Reason>>(what: &str) -> impl FnOnce(E) -> Fault {
    move |why| Fault { what: what.into(), why: why.into(), end: "" }
}

/// How a file was saved.
enum Saved {
    Replaced,
    /// It was written in place, for want of a way to replace it.
    InPlace(Reason),
}

/// What is left of a file that was not saved.
enum Unsaved {
    /// All that was there.
    Whole(Reason),
    /// A part of the text, in place of the old, and whether all of it is in the new file.
    Damaged(Reason, bool),
    /// Maybe nothing of its name.
    Aside(Reason),
}

impl From<Reason> for Unsaved {
    fn from(why: Reason) -> Unsaved {
        Unsaved::Whole(why)
    }
}

/// The editor, and what it knows of the files in it.
pub struct Session {
    pub editor: Editor,
    /// The directory that the program was started in.
    dir: String,
    known: Vec<Known>,
    /// Whether the last event had no memory, which is said only once.
    is_short: bool,
    pub(crate) commands: Commands,
    /// The expression that was searched for last.
    pub(crate) patterns: Patterns,
    /// The marks of windows that have one.
    pub(crate) marks: Vec<Track>,
}

impl Session {
    pub fn new(editor: Editor, dir: String) -> Session {
        Session {
            editor,
            dir,
            known: Vec::new(),
            is_short: false,
            commands: Commands::default(),
            patterns: Patterns::default(),
            marks: Vec::new(),
        }
    }

    /// Take a message of the mouse, and return whether the program is to end.
    pub fn mouse(&mut self, message: Pointer, files: &mut impl Files) -> bool {
        let result = self.editor.mouse(message);
        match self.heed(result).flatten() {
            Some(Task::Run { command, argument }) => self.run(&command, argument.as_ref(), files),
            Some(Task::Look { wanted, click }) => {
                self.look(&wanted, click, files);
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
        let last = argument.map(|piece| piece.bytes.trim_ascii()).filter(|word| !word.is_empty());
        let mut arguments = words.chain(last);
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
            (b"Edit", _) => self.edit(window, command, argument, &dir, files),
            (b"Look", Some(id)) => self.look_for(id, command, argument),
            (b"Get" | b"Put" | b"Look", None) => {
                Err(with(&String::from_utf8_lossy(name))("no window"))
            }
            (b"Kill", _) => {
                self.kill(&dir, arguments);
                Ok(())
            }
            _ => {
                self.start(command, argument, window, &dir);
                Ok(())
            }
        };
        self.report(&dir, result);
        false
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
    pub(crate) fn directory(&mut self, text: TextId) -> String {
        let name = text.window().and_then(|id| self.editor.name(id).ok());
        let dir = name.and_then(names::directory);
        dir.and_then(|dir| names::resolve(&self.dir, dir).ok()).unwrap_or_else(|| self.dir.clone())
    }

    /// The path that a window's name stands for.
    pub(crate) fn path(&mut self, id: WindowId) -> Result<String, Reason> {
        names::resolve(&self.dir, self.editor.name(id)?)
    }

    pub(crate) fn windows(&self) -> Vec<WindowId> {
        self.editor.windows().collect()
    }

    /// Bring the window of the file `path` into sight, or open one.
    pub(crate) fn show(&mut self, path: &str, files: &mut impl Files) -> Result<(), Fault> {
        for id in self.windows() {
            if self.path(id).is_ok_and(|held| held == path) {
                return self.editor.reveal(id).map_err(with(path));
            }
        }
        let stat = stat(path, files).map_err(with(path))?;
        let bytes = stat.as_ref().map_or(Ok(Vec::new()), |stat| self.load(path, stat, files));
        let bytes = bytes.map_err(with(path))?;
        let name = name(path, stat.as_ref());
        let id = self.editor.open(name.as_bytes(), bytes, Side::Active).map_err(with(path))?;
        let is_kept = !stat.as_ref().is_some_and(OwnedStat::is_dir);
        self.editor.set_kept(id, is_kept).map_err(with(path))?;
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
        let is_own = own.is_ok_and(|own| own == path);
        self.fill(id, &path, from.is_none(), is_own, files).map_err(with(&path))
    }

    /// Have the file `path` be the body of a window, which gets its name if it `is_named` by it,
    /// and is taken for saved if that `is_own`.  An error changes nothing.
    pub(crate) fn fill(
        &mut self,
        id: WindowId,
        path: &str,
        is_named: bool,
        is_own: bool,
        files: &mut impl Files,
    ) -> Result<(), Reason> {
        self.editor.check_saved(id)?;
        let stat = files.stat(path)?;
        let bytes = self.load(path, &stat, files)?;
        let name = name(path, Some(&stat));
        if is_named && self.editor.name(id) != Ok(name.as_bytes()) {
            self.fill_named(id, name.as_bytes(), &bytes)?;
        } else {
            self.put_in(id, &bytes)?;
        }
        let mark = self.editor.mark(id)?;
        if is_own {
            self.editor.set_kept(id, !stat.is_dir())?;
        }
        self.editor.mark_saved(id, is_own.then_some(mark))?;
        self.know(id, path, &stat);
        Ok(())
    }

    /// Have `bytes` be the body of a window that gets the name `name`.  That comes first, as it can be
    /// taken back without memory, and a text that is too large for its history can't.
    fn fill_named(&mut self, id: WindowId, name: &[u8], bytes: &[u8]) -> Result<(), Reason> {
        let tag = TextId::Tag(id);
        let is_kept = self.editor.is_kept(id)?;
        let pane = self.editor.desk.pane_mut(tag)?;
        let (before, selection) = (pane.text_mut().mark(), pane.selection());
        self.editor.set_name(id, name)?;
        let result = self.put_in(id, bytes);
        if result.is_err() {
            let pane = self.editor.desk.pane_mut(tag)?;
            while pane.text_mut().mark() != before && pane.undo(false) {}
            pane.select(selection);
            self.editor.set_kept(id, is_kept)?;
        }
        result
    }

    /// What a window for the file `path` has in its body.
    pub(crate) fn load(
        &mut self,
        path: &str,
        stat: &OwnedStat,
        files: &mut impl Files,
    ) -> Result<Vec<u8>, Reason> {
        if stat.is_dir() {
            let mut listing = Listing::default();
            files.list(path, &mut |name, is_dir| listing.add(name, is_dir))?;
            return listing.text();
        }
        if !READABLE.iter().any(|&letter| stat.ty == letter.into()) {
            return Err("is a device, and only files can be opened".into());
        }
        self.with_notice("Get", stat.length as usize, files, |_, files| files.read(path))
    }

    /// Do `work` on `len` bytes, and have `word` on the screen meanwhile if that may take long.
    pub(crate) fn with_notice<F: Files, T>(
        &mut self,
        word: &str,
        len: usize,
        files: &mut F,
        work: impl FnOnce(&mut Session, &mut F) -> T,
    ) -> T {
        if len >= LONG && self.editor.set_notice(word).is_ok() {
            files.show(&mut self.editor);
        }
        let result = work(self, files);
        let _ = self.editor.set_notice("");
        result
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

    pub(crate) fn put(
        &mut self,
        id: WindowId,
        dir: &str,
        to: Option<&[u8]>,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let own = self.path(id);
        let path = to.map_or_else(|| own.clone(), |to| names::resolve(dir, to));
        let path = path.map_err(with("Put"))?;
        let old = self.check_target(id, &path, files).map_err(with(&path))?;
        let is_own = own.is_ok_and(|own| own == path);
        let mark = self.editor.mark(id).map_err(with(&path))?;
        let len = self.editor.text(TextId::Body(id)).map_err(with(&path))?.len();
        let result = self.with_notice("Put", len, files, |session, files| {
            session.save(id, &path, old.as_ref(), files)
        });
        if let Err(Unsaved::Whole(why)) = result {
            return Err(with(&path)(why));
        }
        if let Ok(stat) = files.stat(&path) {
            self.know(id, &path, &stat);
        }
        if is_own {
            let mark = result.is_ok().then_some(mark);
            self.editor.set_kept(id, true).map_err(with(&path))?;
            self.editor.mark_saved(id, mark).map_err(with(&path))?;
        }
        let said = match result {
            Ok(Saved::Replaced) | Err(Unsaved::Whole(_)) => return Ok(()),
            Ok(Saved::InPlace(why)) => format!("written in place: {why}"),
            Err(Unsaved::Damaged(why, true)) => {
                format!("{why}; the file is damaged, and the whole text is in {path}{BESIDE}")
            }
            Err(Unsaved::Damaged(why, false)) => {
                format!("{why}{DAMAGED}")
            }
            Err(Unsaved::Aside(why)) => format!(
                "{why}; if there is no such file now, the old one is {path}{ASIDE} and the new one \
                 {path}{BESIDE}"
            ),
        };
        self.say(dir, &format!("{path}: {said}\n"));
        Ok(())
    }

    /// Write `range` of a text over the file `path`, which isn't the window's.
    pub(crate) fn put_part(
        &mut self,
        id: WindowId,
        path: &str,
        range: Range<usize>,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let old = self.check_target(id, path, files).map_err(with(path))?;
        let result = self.with_notice("Put", range.len(), files, |session, files| {
            session.write_in_place(id, path, range, old.as_ref(), false, files)
        });
        if let Err(Unsaved::Whole(why)) = result {
            return Err(with(path)(why));
        }
        if let Ok(stat) = files.stat(path) {
            self.know(id, path, &stat);
        }
        let Err(Unsaved::Damaged(why, _) | Unsaved::Aside(why)) = result else { return Ok(()) };
        Err(Fault { end: DAMAGED, ..with(path)(why) })
    }

    /// Find out whether a window may write the file `path`, and what is there.
    fn check_target(
        &mut self,
        id: WindowId,
        path: &str,
        files: &mut impl Files,
    ) -> Result<Option<OwnedStat>, Reason> {
        let old = stat(path, files)?;
        if let Some(old) = &old {
            if old.is_dir() {
                return Err("is a directory".into());
            }
            files.check_writable(path)?;
            self.check_known(id, path, old)?;
        }
        Ok(old)
    }

    /// Save the text of a window as the file `path`, which was `old`.
    fn save(
        &mut self,
        id: WindowId,
        path: &str,
        old: Option<&OwnedStat>,
        files: &mut impl Files,
    ) -> Result<Saved, Unsaved> {
        let new = format!("{path}{BESIDE}");
        let whole = 0..self.editor.text(TextId::Body(id)).map_err(Reason::from)?.len();
        let written = self.write(id, &new, whole.clone(), old, files);
        let is_beside = written.is_ok();
        let result = match written {
            Ok(()) => self.replace(id, path, &new, old, files),
            Err(why) => Err(Unsaved::Whole(why)),
        };
        let result = match result {
            Ok(()) => return Ok(Saved::Replaced),
            Err(Unsaved::Whole(why)) if REFUSALS.contains(&why.as_str()) => self
                .write_in_place(id, path, whole, old, is_beside, files)
                .map(|()| Saved::InPlace(why)),
            Err(unsaved) => Err(unsaved),
        };
        if !matches!(result, Err(Unsaved::Aside(_) | Unsaved::Damaged(_, true))) {
            let _ = files.remove(&new);
        }
        result
    }

    /// Write `range` of a text over the file `path`.  `is_beside` says whether the new file has all
    /// of it.
    fn write_in_place(
        &self,
        id: WindowId,
        path: &str,
        range: Range<usize>,
        old: Option<&OwnedStat>,
        is_beside: bool,
        files: &mut impl Files,
    ) -> Result<(), Unsaved> {
        let version = |stat: Option<OwnedStat>| stat.as_ref().map(Version::of);
        let before = version(stat(path, files)?);
        let Err(why) = self.write(id, path, range, old, files) else { return Ok(()) };
        let is_same = stat(path, files).is_ok_and(|now| version(now) == before);
        Err(if is_same { Unsaved::Whole(why) } else { Unsaved::Damaged(why, is_beside) })
    }

    /// Have the file `new`, which was just written, take the place of `path`.
    fn replace(
        &mut self,
        id: WindowId,
        path: &str,
        new: &str,
        old: Option<&OwnedStat>,
        files: &mut impl Files,
    ) -> Result<(), Unsaved> {
        let made = files.stat(new)?;
        if let Some(old) = old
            && made.mode != old.mode
        {
            files.set_mode(new, old.mode)?;
        }
        if let Some(now) = stat(path, files)? {
            self.check_known(id, path, &now)?;
        }
        let Err(why) = files.replace(path, new) else { return Ok(()) };
        match (stat(path, files), old) {
            (Ok(Some(now)), _) if now.is_same_file(&made) => Ok(()),
            (Ok(Some(now)), Some(old)) if now.is_same_file(old) => {
                if (now.length, now.mtime) == (old.length, old.mtime) {
                    self.know(id, path, &now);
                }
                Err(Unsaved::Whole(why))
            }
            (Ok(None), None) => Err(Unsaved::Whole(why)),
            _ => Err(Unsaved::Aside(why)),
        }
    }

    /// Write `range` of a text to a file, with the permissions of `old` if it is a new one.
    fn write(
        &self,
        id: WindowId,
        path: &str,
        range: Range<usize>,
        old: Option<&OwnedStat>,
        files: &mut impl Files,
    ) -> Result<(), Reason> {
        let mode = old.map_or(NEW_MODE, |old| old.mode & PERMISSIONS);
        let text = self.editor.text(TextId::Body(id))?;
        files.write(path, mode, text.slices(range))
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

    pub(crate) fn report(&mut self, dir: &str, result: Result<(), Fault>) {
        if let Err(Fault { what, why, end }) = result {
            self.say(dir, &format!("{what}: {why}{end}\n"));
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
        let _ = self.add_line(dir, text.as_bytes());
    }
}

/// The stat of the file `path`, or `None` when there is none.
pub(crate) fn stat(path: &str, files: &mut impl Files) -> Result<Option<OwnedStat>, Reason> {
    match files.stat(path) {
        Err(err) if err.is_not_found() => Ok(None),
        stat => stat.map(Some),
    }
}

pub(crate) fn lossy(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}

/// The name of a window for the file `path`.
fn name(path: &str, stat: Option<&OwnedStat>) -> String {
    if stat.is_some_and(OwnedStat::is_dir) { names::of_directory(path) } else { path.into() }
}

/// The names in a directory.
#[derive(Default)]
pub(crate) struct Listing {
    bytes: Vec<u8>,
    /// Where each is in the bytes, with its newline.
    lines: Vec<Range<usize>>,
}

impl Listing {
    pub fn add(&mut self, name: &str, is_dir: bool) -> Result<(), Reason> {
        let start = self.bytes.len();
        self.bytes.try_reserve(name.len() + 2).map_err(|_| ERR_NOMEM)?;
        self.lines.try_reserve(1).map_err(|_| ERR_NOMEM)?;
        self.bytes.extend_from_slice(name.as_bytes());
        self.bytes.extend_from_slice(if is_dir { b"/\n" } else { b"\n" });
        self.lines.push(start..self.bytes.len());
        Ok(())
    }

    /// The names, sorted and one on a line, those of directories with a `/`.  One that is there
    /// twice, as in directories bound together, is the name of the first.
    pub fn text(self) -> Result<Vec<u8>, Reason> {
        let Listing { bytes, mut lines } = self;
        let name = |line: &Range<usize>| {
            let line = &bytes[line.start..line.end - 1];
            line.strip_suffix(b"/").unwrap_or(line)
        };
        lines.sort_unstable_by(|a, b| name(a).cmp(name(b)).then(a.start.cmp(&b.start)));
        lines.dedup_by(|next, held| name(next) == name(held));
        let mut text = Vec::new();
        text.try_reserve_exact(bytes.len()).map_err(|_| ERR_NOMEM)?;
        lines.into_iter().for_each(|line| text.extend_from_slice(&bytes[line]));
        Ok(text)
    }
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
