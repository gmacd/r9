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
//! | `Putall` | the file of every text with changes is written, if there is such a file |
//! | `New file ...` | a window for each |
//! | `Zerox [file ...]` | a second window for the text of the window, or of that with the file |
//! | `Look [text]` | the text, or else the selection, is found in the body, as [`find`] says |
//! | `Edit command` | the command, one of `sam`'s, is done on the body, as [`edit`] says |
//! | `Kill [name ...]` | the running commands with these names end, or all |
//! | `Dump [file]` | the state of the editor is written to the file, or to `$home/acme.dump` |
//! | `Load [file]` | the state that `Dump` wrote takes the place of all there is |
//! | `ID` | the number of the window is said |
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
//! # Two windows on one text
//!
//! In the manual `Zerox` is for the window in which something was selected last.  Here it is so
//! when button 1 is added.  Without that it is for the window whose tag it is in, as `Put` is, and
//! with names for those that have these files.  The windows then have one text, one history, one
//! name, and are saved together: what is typed in one is in the other, and what is selected and
//! seen there stays at its text.  `Undo` selects what changed only in the window that it is for.
//! `Del` closes one, and only that of the last asks for changes that aren't saved, but `Edit D`
//! closes all, as there the text is meant.  Each has its own number for `$winid`.  What is said of
//! a file, as that somebody else changed it, is said once for all.
//!
//! What a command has to do with the text is done though its window is closed meanwhile, if another
//! has the text.  A file that button 3 looks for is shown in the window that was used last, if that
//! has it.  Any window can have a second one, also a directory's and `+Errors`.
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
//!   its name and the new one numbers.  The next `Put` or `Get` tries to give the old one its
//!   name back.
//!
//! The new file is called `file.~PID.N`, with the number of the program and the first `N` that no
//! file has, so nothing is written over.  One is left behind when it can't be removed, which is
//! said, or the program is ended in the middle by what it can't catch, or the power goes, and
//! nobody takes it away.
//!
//! The message says which of them it is, and the text counts as unsaved.
//!
//! A file is only written over when it is as this text was read or written last, which is looked
//! at before the new one is written and after that.  Any other needs a second `Put`, and a third
//! if it has changed again in between.
//!
//! `Putall` does as `Put` for one text after the other, and goes on after one that fails.  A text
//! whose file isn't there yet is left out, as the manual says, and so is one without changes whose
//! name is another by now.
//!
//! Only a `Put` to the name that the window has makes the text saved, and only a `Get` from
//! there.
//!
//! # Dump and Load
//!
//! A dump has the columns and windows with their sizes and what is out of sight, the tags, what is
//! selected in them and in the bodies, which windows have one text, and what is seen of each.  It
//! has every text that is in no file, and so all changes that aren't saved.  The manual leaves open
//! what is in the file, and [`dump`](crate::dump) says how that is here.  What was chosen:
//!
//! - A text without changes is read from its file again, as that is by then, and so is a directory.
//!   What can't be read is said, and its window is there with nothing in it, so that the texts
//!   that are only in the dump come back all the same.
//! - A dump is written as `Put` writes a file, over an older one or an empty file without asking,
//!   but never over a file that is none, or a device.  Only its owner can read a new one.
//! - A dump saves no text: `Exit` still asks for them.
//! - `Load` fails the first time when that would lose changes, as `Exit` does.  What was told of
//!   counts until the text is changed or saved, however long that is, and for `Exit` and `Load`
//!   alike: after an `Exit` that asked, a `Load` doesn't.  A file that isn't a whole dump changes
//!   nothing, and neither does want of memory for what is in it, after which all is asked again.
//! - Names without a directory, and commands in the tag at the top, are then in the directory that
//!   the dumped editor was started in.
//! - The first `Put` of a text that was unsaved asks, as the file may be another by now.
//! - A window that a program made may have a command that makes it again: `Load` runs that in place
//!   of the window, unless the window has changes that aren't saved or the command can't start.
//! - Commands go on running, and a text that waited for the output of one is gone.  Their names in
//!   the tag at the top are not dumped.
//!
//! When the window goes, or the program is told to end by a note, and a text isn't saved, it writes
//! a dump too: [`Session::rescue`].  The manual has that in `$home/acme.dump`, but here that is
//! only written by `Dump`.  Each such end makes a new file `$home/acme.dump.N.PID`, so that many
//! programs that end at once don't write over another's, nor over an older one.  It is in `/tmp`,
//! which is gone when the power is, only if `$home` can't be written, and what is said names the
//! reason.  A part that was written before an error stays.
//!
//! `N` is one more than the highest number that a dump in `$home` has.  The file of `Dump` has one
//! too, on its second line, which is counted in the same way.  So the newest is known without a
//! clock, as some machines have none.  Programs that end at once may take the same number.
//!
//! `acme -l` without a file takes the dump in `$home` with the highest number that is whole.  The
//! last line in `+Errors` names it, after some of the others: [`Session::restore_newest`].  Nobody
//! removes the files but the user.
//!
//! `Load` reads up to 1000 windows and 256 MB.  `Dump` writes no more, and what is written at the
//! end may be more, and then it is said that it is too large for `Load`.
//!
//! Two programs that write one dump at once with `Dump` have each a new file of its own, and the
//! one that ends last has its dump in place.  If they rename in the same moment, one may fail and
//! says so.
//!
//! What can be undone, the marks of `Edit`, what was cut last and where something was selected last
//! are not in a dump.  Windows get new numbers.
//!
//! # What was cut
//!
//! `Cut`, `Snarf` and the like write what was cut to `/dev/snarf`, by [`Session::share_snarf`], and
//! `Paste` takes what is there, so that it goes from any window to any other.  The editor has its
//! own copy, which is pasted when there is no such file or it can't be read or written.  A text that
//! is too large for it is only in the editor, which is said, and then the file is emptied, so
//! that no older text is pasted for it anywhere.  For a moment before that it has a part of the
//! text.  When another program empties the file, `Paste` does nothing.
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
use ninep::{DMTMP, Stat};

use crate::body::BodyId;
use crate::commands::{Commands, Job};
use crate::dump::{self, Dump, TopTag, Wanted};
use crate::editor::{Editor, Error, Piece, Shared, Side, Task, TextId, Track, WindowId, copied};
use crate::events::{IS_OWN, Origin, Pointed};
use crate::names;

/// The permissions of a new file.
const NEW_MODE: u32 = 0o666;

/// Those of a new dump, which may have any text in it.
const DUMP_MODE: u32 = 0o600;

/// The most names for a new file that are tried.
const NUMBER_MAX: usize = 9999;

/// What no number of a dump reaches.
const LAST: usize = usize::MAX / 2;

/// The most other dumps that are looked at and named when the newest is loaded.
const SHOWN: usize = 10;

/// How often something is tried that a note ends.
const TRIES: usize = 20;

/// The file for `Dump` and `Load` when none is named.
const DUMP: &str = "acme.dump";

/// Where a dump goes when the home has no room.  It is lost when the machine is halted.
const IN_MEMORY: &str = "/tmp";

/// The bits of a mode that are permissions.
const PERMISSIONS: u32 = 0o777;

/// What the name of an old file has at its end while the new one takes its place.
const ASIDE: &str = ".~old";

/// What is said after an error in the middle of the only copy.
const DAMAGED: &str = "; the file is damaged, and the whole text is only in the window";

/// The file with what was cut or copied last in any window, as messages name it.
const SNARF: &str = "/dev/snarf";

/// What is said when that can't be read, and when it doesn't take a text.
const OWN: &str = "; what was cut in acme last is pasted";
const ALONE: &str = "; what was cut can be pasted only in acme";

/// The bytes of a file that may take long to read or write.
const LONG: usize = 128 << 10;

/// The devices whose files are read as texts: what is mounted, the files of the kernel's own, the
/// environment and the processes.
const READABLE: [u8; 4] = *b"Mrep";

/// The errors for a file that can't take the place of another, or of a directory that takes no
/// new ones.  `file already exists` is said where the directory for new files, of several bound
/// together, has one that the old hides.  A full or broken disk has others, and there a write in
/// place could lose both texts.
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

/// The names of the commands that are done here, besides those of [`command`](crate::command).
const COMMANDS: [&[u8]; 11] = [
    b"Exit", b"Putall", b"Dump", b"Load", b"Get", b"Put", b"Edit", b"Look", b"Zerox", b"Kill",
    b"ID",
];

/// Whether the first word of `command` is the name of a command that is no program.
fn is_own(command: &[u8]) -> bool {
    let name = command.split(u8::is_ascii_whitespace).find(|word| !word.is_empty());
    name.is_some_and(|name| crate::command::OWN.contains(&name) || COMMANDS.contains(&name))
}

/// The files, as the system calls reach them by their paths.
pub trait Files {
    /// Show what has changed in the editor, before something that takes long.
    fn show(&mut self, editor: &mut Editor);
    /// Move the mouse to a point of the screen, if that can be done.
    fn point(&mut self, x: i32, y: i32);
    /// What was cut or copied last in any program, or `None` when there is no place for that.
    fn snarf(&mut self) -> Result<Option<Vec<u8>>, Reason>;
    /// Have that be `bytes`.  After an error it may be a part of them.
    fn set_snarf(&mut self, bytes: &[u8]) -> Result<(), Reason>;
    /// The number of this program, which no other has while it lives.
    fn pid(&mut self) -> u64;
    /// The time in milliseconds, from any start.
    fn now(&mut self) -> u64;
    fn stat(&mut self, path: &str) -> Result<OwnedStat, Reason>;
    fn read(&mut self, path: &str) -> Result<Vec<u8>, Reason>;
    /// Read as much of the start of a file as `to` has room for, and return how much that is.
    fn start(&mut self, path: &str, to: &mut [u8]) -> Result<usize, Reason>;
    /// Give `each` the name of everything in a directory, and whether it is one.
    fn list(
        &mut self,
        path: &str,
        each: &mut dyn FnMut(&str, bool) -> Result<(), Reason>,
    ) -> Result<(), Reason>;
    /// Find out whether a file that is there may be written.
    fn check_writable(&mut self, path: &str) -> Result<(), Reason>;
    /// Make a file with these permissions, or empty the one that is there, and write the
    /// pieces to it, one after the other.  [`DMTMP`] in `mode` is left out where the server doesn't
    /// take it.
    fn write(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Reason>;
    /// Do as [`write`](Files::write) with the pieces that `give` gives, one after the other.
    fn write_by(&mut self, path: &str, mode: u32, give: &mut Give) -> Result<(), Reason>;
    fn set_mode(&mut self, path: &str, mode: u32) -> Result<(), Reason>;
    /// Put the file `new` in the place of `path`, both in one directory, and give it `mode` with the
    /// name, unless that is the one of [`Stat::unchanged`].  It is [`ERR_BOUND`] or
    /// [`ERR_ELSEWHERE`], and nothing is changed, when their paths don't lead there.
    fn replace(&mut self, path: &str, new: &str, mode: u32) -> Result<(), Reason>;
    fn remove(&mut self, path: &str) -> Result<(), Reason>;
}

/// What differs between two states of a file.
#[derive(Clone, PartialEq)]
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

/// A file as a text may be written over it: as it was read or written from there last, or as it
/// was when the user was told that it is another.
#[derive(Clone, PartialEq)]
pub(crate) struct Known {
    body: BodyId,
    path: String,
    version: Version,
    /// Whether the user was told, and hasn't read or written it since.
    is_told: bool,
}

/// What gives the pieces of a file to what it is given.
pub type Give<'a> =
    dyn FnMut(&mut dyn FnMut(&[u8]) -> Result<(), Reason>) -> Result<(), Reason> + 'a;

/// What is written to a file.
#[derive(Clone, Copy)]
enum Source<'a> {
    Body(WindowId),
    /// It is no window's, and may be written over whatever is there.
    Dump(&'a [u8]),
}

/// A file that was read.
struct Loaded {
    path: String,
    stat: OwnedStat,
    bytes: Vec<u8>,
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
    /// A part of the text, in place of the old, and the new file, if all of it is there.
    Damaged(Reason, Option<String>),
    /// Maybe nothing of its name, but the new file.
    Aside(Reason, String),
    /// The new text, which may not be on the disk yet.
    Placed(Reason),
}

/// What is said of a save that didn't go as it should, and where the text is then.  `held` says it
/// when it is in no file.
fn told(path: &str, result: Result<Saved, Unsaved>, held: &str) -> Option<String> {
    let said = match result {
        Ok(Saved::Replaced) => return None,
        Ok(Saved::InPlace(why)) => format!("written in place: {why}"),
        Err(Unsaved::Whole(why)) => format!("{why}"),
        Err(Unsaved::Damaged(why, Some(new))) => {
            format!("{why}; the file is damaged, and the whole text is in {new}")
        }
        Err(Unsaved::Placed(why)) => format!("{why}; the new text may not be on the disk yet"),
        Err(Unsaved::Damaged(why, None)) => format!("{why}{held}"),
        Err(Unsaved::Aside(why, new)) => format!(
            "{why}; if there is no such file now, the old one is {path}{ASIDE} and the new one \
             {new}"
        ),
    };
    Some(format!("{path}: {said}\n"))
}

/// The first of these numbers with a path that nothing has.
fn free(
    paths: impl Iterator<Item = (usize, String)>,
    files: &mut impl Files,
) -> Result<(usize, String), Reason> {
    for (number, path) in paths {
        if patiently(|| stat(&path, files))?.is_none() {
            return Ok((number, path));
        }
    }
    Err("there are too many files like it".into())
}

/// Take the mark off a new file, if it has it, so that it stays after a loss of power.
fn unmark(new: &str, files: &mut impl Files) -> Result<(), Reason> {
    let mode = patiently(|| files.stat(new))?.mode;
    if mode & DMTMP == 0 { Ok(()) } else { patiently(|| files.set_mode(new, mode & !DMTMP)) }
}

/// The path for a new file beside `path`, which no other living program makes.
fn beside(path: &str, files: &mut impl Files) -> Result<String, Reason> {
    let pid = files.pid();
    let paths = (1..=NUMBER_MAX).map(|number| (number, format!("{path}.~{pid}.{number}")));
    free(paths, files).map(|(_, path)| path)
}

/// Do `work` again while a note ends it.
fn patiently<T>(mut work: impl FnMut() -> Result<T, Reason>) -> Result<T, Reason> {
    for _ in 1..TRIES {
        match work() {
            Err(why) if why.is_interrupted() => (),
            result => return result,
        }
    }
    work()
}

/// The number in the name of a dump that a program wrote as it ended.
fn numbered(name: &str) -> Option<usize> {
    let (number, pid) = name.strip_prefix(DUMP)?.strip_prefix('.')?.split_once('.')?;
    pid.parse::<u64>().ok()?;
    number.parse().ok().filter(|&number| number < LAST)
}

/// The number of the dump `path` that `Dump` wrote, or 0 if it has none.
fn number_inside(path: &str, files: &mut impl Files) -> usize {
    let mut start = [0; dump::START];
    let read = patiently(|| match stat(path, files)? {
        Some(stat) if is_readable(&stat) => files.start(path, &mut start),
        _ => Ok(0),
    });
    Some(dump::number(&start[..read.unwrap_or(0)])).filter(|&number| number < LAST).unwrap_or(0)
}

/// The number for a new dump, one more than the highest in the directory `dir`.  What can't be
/// read there doesn't count.
fn next_number(dir: &str, files: &mut impl Files) -> usize {
    let mut highest = number_inside(&in_directory(dir, DUMP), files);
    let _ = patiently(|| {
        files.list(dir, &mut |name, _| {
            highest = highest.max(numbered(name).unwrap_or(0));
            Ok(())
        })
    });
    highest + 1
}

fn in_directory(dir: &str, name: &str) -> String {
    format!("{}/{name}", dir.trim_end_matches('/'))
}

/// Whether it is a file with a text, and no directory or device.
fn is_readable(stat: &OwnedStat) -> bool {
    !stat.is_dir() && READABLE.iter().any(|&letter| stat.ty == letter.into())
}

impl From<Reason> for Unsaved {
    fn from(why: Reason) -> Unsaved {
        Unsaved::Whole(why)
    }
}

/// The editor, and what it knows of the files in it.
pub struct Session {
    pub editor: Editor,
    /// The directory that the program was started in, or what was loaded.
    dir: String,
    /// The one that has the file for `Dump`.
    home: String,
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
            home: dir.clone(),
            dir,
            known: Vec::new(),
            is_short: false,
            commands: Commands::default(),
            patterns: Patterns::default(),
            marks: Vec::new(),
        }
    }

    /// The directory of the tags that are no window's.
    pub(crate) fn dir(&self) -> &String {
        &self.dir
    }

    /// Have the file for `Dump` be in this directory, and not in the one that was given at first.
    pub fn set_home(&mut self, home: String) {
        self.home = home;
    }

    /// Take a message of the mouse, and return whether the program is to end.
    pub fn mouse(&mut self, message: Pointer, files: &mut impl Files) -> bool {
        let result = self.with_snarf(files, |editor, shared| editor.mouse(message, shared));
        let is_end = self.heed(result).flatten().is_some_and(|task| self.perform(task, files));
        self.tell_changes(Origin::Mouse);
        is_end
    }

    /// Do `work`, which may paste what was cut in any program.
    pub(crate) fn with_snarf<T>(
        &mut self,
        files: &mut impl Files,
        work: impl FnOnce(&mut Editor, Shared) -> T,
    ) -> T {
        self.share_snarf(files);
        let mut why = None;
        let mut shared = || {
            files.snarf().unwrap_or_else(|err| {
                why = Some(err);
                None
            })
        };
        let result = work(&mut self.editor, &mut shared);
        if let Some(why) = why {
            self.say(&self.dir.clone(), &format!("{SNARF}: {why}{OWN}\n"));
        }
        result
    }

    /// Do what the editor can't, and return whether the program is to end.
    pub(crate) fn perform(&mut self, task: Task, files: &mut impl Files) -> bool {
        match task {
            Task::Run { command, argument } => return self.run(&command, argument.as_ref(), files),
            Task::Look { wanted, click } => self.look(&wanted, click, files),
            Task::Tell { is_run, wanted, click, argument } => {
                let result = self.tell(is_run, wanted, click, argument, files);
                self.heed(result);
            }
        }
        false
    }

    /// Tell the program that reads the events of a window what a button pointed at.
    fn tell(
        &mut self,
        is_run: bool,
        wanted: Piece,
        click: Option<usize>,
        argument: Option<Piece>,
        files: &mut impl Files,
    ) -> Result<(), Error> {
        let (flag, range) = if is_run {
            (if is_own(&wanted.bytes) { IS_OWN } else { 0 }, wanted.range.clone())
        } else {
            self.foresee(&wanted, click, files)?
        };
        if range.is_empty() && click.is_some() {
            return Ok(());
        }
        let place = argument.as_ref().and_then(|piece| self.place(piece)).unwrap_or_default();
        let argument = argument.map(|piece| (piece, &place[..]));
        self.editor.tell(Pointed { text: wanted.text, is_run, flag, click, range, argument })
    }

    /// Tell the programs that read events what has changed, and why, and the user of one that
    /// doesn't read.
    pub(crate) fn tell_changes(&mut self, origin: Origin) {
        self.editor.tell_changes(origin);
        while let Some(id) = self.editor.next_lost() {
            let dir = self.directory(TextId::Tag(id));
            let name = lossy(self.editor.name(id).unwrap_or_default());
            self.say(&dir, &format!("{name}: the program that has its events doesn't read them\n"));
            self.editor.tell_changes(Origin::File);
        }
    }

    /// Have other programs get what was cut or copied here since the last call.  When that fails,
    /// as it is too large, they are to get nothing rather than what was cut before it, and this
    /// editor pastes its own.  If that fails too, the next call tries again, and until one succeeds
    /// what they cut isn't pasted here.  Either is said once.
    pub fn share_snarf(&mut self, files: &mut impl Files) {
        let Some(bytes) = self.editor.new_snarf() else { return };
        match files.set_snarf(bytes) {
            Err(why) if !why.is_not_found() => {
                let is_empty = files.set_snarf(b"").is_ok();
                if self.editor.delay_snarf() {
                    self.say(&self.dir.clone(), &format!("{SNARF}: {why}{ALONE}\n"));
                }
                if is_empty {
                    self.editor.keep_snarf();
                }
            }
            _ => self.editor.share_snarf(),
        }
    }

    /// Take a message of the keyboard.
    pub fn key(&mut self, key: Key) {
        let result = self.editor.key(key);
        self.heed(result);
        self.tell_changes(Origin::Keyboard);
    }

    /// Repeat what is held, as [`Editor::tick`] does.
    pub fn tick(&mut self) {
        let result = self.editor.tick();
        self.heed(result);
        self.tell_changes(Origin::Keyboard);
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
        let words = command.bytes.split(u8::is_ascii_whitespace);
        let mut words = words.filter(|word| !word.is_empty()).peekable();
        let Some(name) = words.next() else { return false };
        let last = argument.map(|piece| piece.bytes.trim_ascii()).filter(|word| !word.is_empty());
        let dir = self.directory(command.text);
        let window = command.text.window().or(self.editor.last().and_then(TextId::window));
        let result = match (name, window) {
            (b"Exit", _) => return self.can_leave(),
            (b"New", _) => {
                words.chain(last).for_each(|name| self.open_in(&dir, name, files));
                Ok(())
            }
            (b"Putall", _) => {
                self.put_all(files);
                Ok(())
            }
            (b"Dump", _) => self.dump(&dir, words.next().or(last), files),
            (b"Load", _) => self.load_dump(&dir, words.next().or(last), files),
            (b"Get", Some(id)) => self.get(id, &dir, words.next().or(last), files),
            (b"Put", Some(id)) => self.put(id, &dir, words.next().or(last), files),
            (b"Edit", _) => self.edit(window, command, argument, &dir, files),
            (b"Look", Some(id)) => self.look_for(id, command, argument),
            (b"Zerox", _) if words.peek().is_some() => {
                words.try_for_each(|name| self.zerox_file(&dir, name))
            }
            (b"Zerox", Some(id)) => {
                let id = argument.and_then(|piece| piece.text.window()).unwrap_or(id);
                self.editor.open_twin(id).map(drop).map_err(with("Zerox"))
            }
            (b"ID", Some(id)) => {
                self.say(&dir, &format!("{}\n", id.0));
                Ok(())
            }
            (b"Get" | b"Put" | b"Look" | b"Zerox" | b"ID", None) => {
                Err(with(&String::from_utf8_lossy(name))("no window"))
            }
            (b"Kill", _) => {
                self.kill(&dir, words.chain(last));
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

    /// Open a second window for the one that has the file `name`.
    fn zerox_file(&mut self, dir: &str, name: &[u8]) -> Result<(), Fault> {
        let shown = lossy(name);
        let path = names::resolve(dir, name).map_err(with(&shown))?;
        let id = self.holder(&path).ok_or_else(|| with(&path)("no such window"))?;
        self.editor.open_twin(id).map(drop).map_err(with(&path))
    }

    /// Whether all windows can go.  Changes that would be lost are told of once.
    fn can_leave(&mut self) -> bool {
        let mut is_end = true;
        for id in self.texts() {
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

    /// One window for each text.
    fn texts(&self) -> Vec<WindowId> {
        self.editor.texts().collect()
    }

    /// Bring the window of the file `path` into sight, or open one.
    pub(crate) fn show(&mut self, path: &str, files: &mut impl Files) -> Result<(), Fault> {
        if let Some(id) = self.holder(path) {
            return self.editor.reveal(id).map_err(with(path));
        }
        let stat = stat(path, files).map_err(with(path))?;
        let bytes = stat.as_ref().map_or(Ok(Vec::new()), |stat| self.load(path, stat, files));
        let bytes = bytes.map_err(with(path))?;
        let name = name(path, stat.as_ref());
        let id = self.editor.open(name.as_bytes(), bytes, Side::Active).map_err(with(path))?;
        let is_kept = !stat.as_ref().is_some_and(OwnedStat::is_dir);
        self.editor.set_kept(id, is_kept).map_err(with(path))?;
        if let Some(stat) = &stat {
            self.editor.set_from_file(id).map_err(with(path))?;
            self.know(id, path, stat);
        }
        Ok(())
    }

    pub(crate) fn get(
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

    /// Have `bytes` be the body of a window that gets the name `name`.  That comes first, as it can
    /// be taken back without memory, and a text that is too large for its history can't.
    fn fill_named(&mut self, id: WindowId, name: &[u8], bytes: &[u8]) -> Result<(), Reason> {
        let is_kept = self.editor.is_kept(id)?;
        let before = self.editor.tags(id)?;
        self.editor.set_name(id, name)?;
        let result = self.put_in(id, bytes);
        if result.is_err() {
            self.editor.restore_tags(before);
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
        if !is_readable(stat) {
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
            session.save(Source::Body(id), &path, old.as_ref(), dir, files)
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
        if let Some(said) = told(&path, result, DAMAGED) {
            self.say(dir, &said);
        }
        Ok(())
    }

    /// Do as `Put` for a program.  What it is refused, which `refused` keeps, is news to the user
    /// still.
    pub(crate) fn put_for_program(
        &mut self,
        id: WindowId,
        dir: &str,
        refused: &mut Option<Known>,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let before = self.known_of(id);
        let own = before.clone().filter(|known| !known.is_told);
        self.set_known_of(id, own.clone());
        let mut result = self.put(id, dir, None, files);
        let now = self.known_of(id);
        if result.is_err() && now != own {
            if now == *refused {
                result = self.put(id, dir, None, files);
            }
            *refused = now;
        }
        if result.is_err() {
            self.set_known_of(id, before);
        }
        result
    }

    /// The file that a window may write over, of its own name.
    fn known_of(&mut self, id: WindowId) -> Option<Known> {
        let (body, path) = (self.editor.body_id(id).ok()?, self.path(id).ok()?);
        self.known.iter().find(|known| known.body == body && known.path == path).cloned()
    }

    fn set_known_of(&mut self, id: WindowId, new: Option<Known>) {
        if let (Ok(body), Ok(path)) = (self.editor.body_id(id), self.path(id)) {
            self.known.retain(|known| known.body != body || known.path != path);
            self.known.extend(new);
        }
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
            session.write_in_place(Source::Body(id), path, range, old.as_ref(), None, files)
        });
        if let Err(Unsaved::Whole(why)) = result {
            return Err(with(path)(why));
        }
        if let Ok(stat) = files.stat(path) {
            self.know(id, path, &stat);
        }
        let Err(Unsaved::Damaged(why, _) | Unsaved::Aside(why, _) | Unsaved::Placed(why)) = result
        else {
            return Ok(());
        };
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

    /// Save a text as the file `path`, which was `old`.  The new file has [`DMTMP`] until it has the
    /// name, so that `diskfs -r` can remove one that a loss of power left, but not where it may be
    /// the only whole copy.
    fn save(
        &mut self,
        source: Source,
        path: &str,
        old: Option<&OwnedStat>,
        dir: &str,
        files: &mut impl Files,
    ) -> Result<Saved, Unsaved> {
        let new = beside(path, files);
        let whole = 0..match source {
            Source::Body(id) => self.editor.text(TextId::Body(id)).map_err(Reason::from)?.len(),
            Source::Dump(bytes) => bytes.len(),
        };
        let written = new.as_ref().map_err(|why| *why).and_then(|new| {
            self.write(source, new, whole.clone(), old, DMTMP, files)?;
            Ok(new.as_str())
        });
        let result = match &written {
            Ok(new) => self.replace(source, path, new, old, files),
            Err(why) => Err(Unsaved::Whole(*why)),
        };
        let result = match result {
            Ok(()) => return Ok(Saved::Replaced),
            Err(Unsaved::Whole(why)) if REFUSALS.contains(&why.as_str()) => self
                .write_in_place(source, path, whole, old, written.ok(), files)
                .map(|()| Saved::InPlace(why)),
            Err(unsaved) => Err(unsaved),
        };
        let result = match result {
            Err(Unsaved::Aside(why, new)) if unmark(&new, files).is_err() => {
                Err(Unsaved::Aside(why, format!("{new}, until the machine starts again")))
            }
            result => result,
        };
        if let Ok(new) = &new
            && !matches!(result, Err(Unsaved::Aside(..) | Unsaved::Damaged(_, Some(_))))
        {
            let removed = patiently(|| files.remove(new));
            if let Err(why) = removed
                && !matches!(patiently(|| stat(new, files)), Ok(None))
            {
                self.say(dir, &format!("{path}: the new file {new} is left: {why}\n"));
            }
        }
        result
    }

    /// Write `range` of a text over the file `path`.  `is_beside` says whether the new file has all
    /// of it.
    fn write_in_place(
        &self,
        source: Source,
        path: &str,
        range: Range<usize>,
        old: Option<&OwnedStat>,
        beside: Option<&str>,
        files: &mut impl Files,
    ) -> Result<(), Unsaved> {
        let version = |stat: Option<OwnedStat>| stat.as_ref().map(Version::of);
        let before = version(stat(path, files)?);
        if let Some(new) = beside {
            unmark(new, files)?;
        }
        let Err(why) = self.write(source, path, range, old, 0, files) else { return Ok(()) };
        let is_same = stat(path, files).is_ok_and(|now| version(now) == before);
        Err(if is_same {
            Unsaved::Whole(why)
        } else {
            Unsaved::Damaged(why, beside.map(String::from))
        })
    }

    /// Have the file `new`, which was just written, take the place of `path`.  If that fails with
    /// the file in its place, the mode is set once more, which also has the server bring the name to
    /// its disk.
    fn replace(
        &mut self,
        source: Source,
        path: &str,
        new: &str,
        old: Option<&OwnedStat>,
        files: &mut impl Files,
    ) -> Result<(), Unsaved> {
        let made = files.stat(new)?;
        let mark = made.mode & DMTMP;
        let mode = old.map_or(made.mode, |old| old.mode) & !DMTMP;
        if made.mode != mode | mark {
            files.set_mode(new, mode | mark)?;
        }
        if let Source::Body(id) = source
            && let Some(now) = stat(path, files)?
        {
            self.check_known(id, path, &now)?;
        }
        let mode = if mark == 0 { Stat::unchanged().mode } else { mode };
        let Err(why) = files.replace(path, new, mode) else { return Ok(()) };
        match (stat(path, files), old) {
            (Ok(Some(now)), _) if now.is_same_file(&made) => {
                patiently(|| files.set_mode(path, mode)).map_err(Unsaved::Placed)
            }
            (Ok(Some(now)), Some(old)) if now.is_same_file(old) => {
                if let Source::Body(id) = source
                    && (now.length, now.mtime) == (old.length, old.mtime)
                {
                    self.know(id, path, &now);
                }
                Err(Unsaved::Whole(why))
            }
            (Ok(None), None) => Err(Unsaved::Whole(why)),
            _ => Err(Unsaved::Aside(why, new.into())),
        }
    }

    /// Write `range` of a text to a file, with the permissions of `old` and `mark` if it is a new
    /// one.
    fn write(
        &self,
        source: Source,
        path: &str,
        range: Range<usize>,
        old: Option<&OwnedStat>,
        mark: u32,
        files: &mut impl Files,
    ) -> Result<(), Reason> {
        let (pieces, mode) = match source {
            Source::Body(id) => (self.editor.text(TextId::Body(id))?.slices(range), NEW_MODE),
            Source::Dump(bytes) => ([&bytes[range], &b""[..]], DUMP_MODE),
        };
        files.write(path, mark | old.map_or(mode, |old| old.mode & PERMISSIONS), pieces)
    }

    fn put_all(&mut self, files: &mut impl Files) {
        for id in self.texts() {
            let is_unsaved = self.editor.is_unsaved(id) == Ok(true);
            let Some(path) = self.path(id).ok().filter(|_| is_unsaved) else { continue };
            let dir = self.directory(TextId::Body(id));
            let result = match stat(&path, files) {
                Ok(Some(stat)) if !stat.is_dir() => self.put(id, &dir, None, files),
                Ok(_) => Ok(()),
                Err(why) => Err(with(&path)(why)),
            };
            self.report(&dir, result);
        }
    }

    /// Write a dump because the program ends without having been told to by `Exit`, if a text isn't
    /// saved, and return what is to be said of that.
    pub fn rescue(&mut self, files: &mut impl Files) -> Result<Option<String>, String> {
        if !self.editor.texts().any(|id| self.editor.is_unsaved(id) == Ok(true)) {
            return Ok(None);
        }
        let tag = self.lasting_tag().unwrap_or_default();
        let number = next_number(&self.home, files);
        let whole = dump::write(&self.editor, &self.dir, &tag, number).ok();
        let (mut faults, mut parts) = (String::new(), String::new());
        for dir in [&self.home[..], IN_MEMORY] {
            match self.rescue_in(dir, whole.as_deref(), &tag, &mut parts, files) {
                Ok((path, is_loadable)) => {
                    let end = if dir == IN_MEMORY { ", which a halt empties" } else { "" };
                    let limit = if is_loadable { "" } else { ", which is too large for Load" };
                    let why = if faults.is_empty() { "" } else { "; not in " };
                    let faults = faults.trim_end_matches("; ");
                    return Ok(Some(format!(
                        "what isn't saved is in {path}{end}{limit}{why}{faults}{parts}"
                    )));
                }
                Err(why) => faults += &format!("{dir}: {why}; "),
            }
        }
        Err(format!("{faults}what isn't saved is lost{parts}"))
    }

    /// Write a dump to a new file in `dir`, and return its path and whether `Load` can read it.
    /// What is left of one that failed is added to `parts`.
    fn rescue_in(
        &self,
        dir: &str,
        whole: Option<&[u8]>,
        tag: &TopTag,
        parts: &mut String,
        files: &mut impl Files,
    ) -> Result<(String, bool), Reason> {
        let first = next_number(dir, files);
        let pid = files.pid();
        let paths = (first..first + NUMBER_MAX)
            .map(|number| (number, in_directory(dir, &format!("{DUMP}.{number}.{pid}"))));
        let mut broken: Vec<String> = Vec::new();
        let result = patiently(|| {
            let (number, path) = free(paths.clone(), files)?;
            let mut len = 0;
            let written = match whole {
                Some(bytes) => files.write(&path, DUMP_MODE, [bytes, b""]),
                None => files.write_by(&path, DUMP_MODE, &mut |put| {
                    len = 0;
                    dump::write_to(&self.editor, &self.dir, tag, number, &mut |piece| {
                        len += piece.len();
                        put(piece)
                    })
                }),
            };
            if let Err(why) = written {
                match patiently(|| stat(&path, files)) {
                    Ok(None) => (),
                    Ok(Some(stat)) if stat.length == 0 => drop(files.remove(&path)),
                    _ => broken.push(path),
                }
                return Err(why);
            }
            Ok((path, whole.is_some() || dump::is_loadable(&self.editor, len)))
        });
        for path in broken {
            if result.is_err() || patiently(|| files.remove(&path)).is_err() {
                *parts += &format!("; a part of it is in {path}");
            }
        }
        result
    }

    /// Have the dump in the home with the highest number that is whole in place of all.  The last
    /// line that is said names it, and those before some of the others.
    pub fn restore_newest(&mut self, files: &mut impl Files) {
        let home = self.home.clone();
        let mut found: Vec<(usize, String)> = Vec::new();
        let mut has_own = false;
        let listed = files.list(&home, &mut |name, is_dir| {
            has_own |= name == DUMP && !is_dir;
            if let Some(number) = numbered(name).filter(|_| !is_dir) {
                found.push((number, in_directory(&home, name)));
            }
            Ok(())
        });
        if has_own {
            let path = in_directory(&home, DUMP);
            found.push((number_inside(&path, files), path));
        }
        found.sort_unstable();
        let (mut others, mut more) = (String::new(), 0_usize);
        let mut taken = None;
        for (at, (number, path)) in found.iter().rev().enumerate() {
            let result = if taken.is_none() {
                self.load_dump("/", Some(path.as_bytes()), files)
            } else if at <= SHOWN {
                self.check_whole(path, files).map_err(with(path))
            } else {
                Ok(())
            };
            if result.is_ok() && taken.is_none() {
                taken = Some((number, path));
            } else if at >= SHOWN + usize::from(taken.is_some()) {
                more += 1;
            } else {
                let why = result.err().map(|fault| format!(": {}{}", fault.why, fault.end));
                others += &format!("{path}{}\n", why.unwrap_or_default());
            }
        }
        let mut said = String::new();
        if !others.is_empty() {
            said = format!("other dumps, the newest first:\n{others}");
        }
        if more > 0 {
            said += &format!("and {more} more\n");
        }
        if let Err(why) = listed {
            said += &format!("{home}: {why}\n");
        }
        said += &match taken {
            Some((number, path))
                if found.iter().filter(|(other, _)| other == number).count() > 1 =>
            {
                format!("{path}: loaded, and there is another with its number\n")
            }
            Some((_, path)) => format!("{path}: loaded\n"),
            None => format!("{home}: no dump to load\n"),
        };
        self.say_in_sight(&said);
    }

    /// Find out whether a file is a whole dump.
    fn check_whole(&mut self, path: &str, files: &mut impl Files) -> Result<(), Reason> {
        let stat = files.stat(path)?;
        let bytes = self.load(path, &stat, files)?;
        Dump::parse(&bytes).map(drop)
    }

    /// Say something about the editor's own directory, and have its end in sight, wherever a window
    /// for that was.
    fn say_in_sight(&mut self, text: &str) {
        let dir = self.dir.clone();
        self.say(&dir, text);
        if let Ok(id) = self.errors_window(&dir, true) {
            let body = TextId::Body(id);
            let len = self.editor.text(body).map_or(0, |text| text.len());
            let _ = self.editor.show(body, len);
        }
    }

    /// The path of the file for `Dump` and `Load`, which is called `name` in the directory `dir`.
    fn dump_path(&self, dir: &str, name: Option<&[u8]>) -> Result<String, Fault> {
        let path = name.map_or_else(
            || names::resolve(&self.home, DUMP.as_bytes()),
            |name| names::resolve(dir, name),
        );
        path.map_err(with(&lossy(name.unwrap_or(DUMP.as_bytes()))))
    }

    /// Write the state of the editor to a file.
    pub(crate) fn dump(
        &mut self,
        dir: &str,
        to: Option<&[u8]>,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let path = self.dump_path(dir, to)?;
        let old = self.check_dump(&path, files).map_err(with(&path))?;
        let tag = self.lasting_tag().map_err(with("Dump"))?;
        let number = next_number(&self.home, files);
        let bytes = dump::write(&self.editor, &self.dir, &tag, number).map_err(with("Dump"))?;
        let result = self.with_notice("Dump", bytes.len(), files, |session, files| {
            session.save(Source::Dump(&bytes), &path, old.as_ref(), dir, files)
        });
        if let Some(said) = told(&path, result, "; the file is damaged") {
            self.say(dir, &said);
        }
        Ok(())
    }

    /// Find out whether a dump may be written to the file `path`, and what is there.
    fn check_dump(
        &mut self,
        path: &str,
        files: &mut impl Files,
    ) -> Result<Option<OwnedStat>, Reason> {
        let old = stat(path, files)?;
        if let Some(old) = &old {
            if old.is_dir() {
                return Err("is a directory".into());
            }
            files.check_writable(path)?;
            let bytes = self.load(path, old, files)?;
            let is_empty = old.length == 0 && bytes.is_empty();
            if !is_empty && !bytes.starts_with(dump::HEAD) {
                return Err("not written, as the file there is no dump".into());
            }
        }
        Ok(old)
    }

    /// Have the state that `Dump` wrote to the file `name` in place of all.
    pub fn restore(&mut self, name: &str, files: &mut impl Files) {
        let dir = self.dir.clone();
        let result = self.load_dump(&dir, Some(name.as_bytes()), files);
        self.report(&dir, result);
    }

    pub(crate) fn load_dump(
        &mut self,
        dir: &str,
        from: Option<&[u8]>,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let path = self.dump_path(dir, from)?;
        let stat = files.stat(&path).map_err(with(&path))?;
        if stat.is_dir() {
            return Err(with(&path)("is a directory"));
        }
        let bytes = self.load(&path, &stat, files).map_err(with(&path))?;
        let dump = Dump::parse(&bytes).map_err(with(&path))?;
        if !self.can_leave() {
            return Ok(());
        }
        let mut last_id = self.editor.last_id();
        let mut faults = Vec::new();
        let mut read = Vec::new();
        let desk = dump.build(&mut last_id, |id, name, wanted| {
            match self.read_dumped(dump.dir, name, wanted, files) {
                Ok(Some(Loaded { path, stat, bytes })) => {
                    read.push((id, path, stat));
                    Ok(bytes)
                }
                Ok(None) => Ok(Vec::new()),
                Err(fault) => {
                    faults.push(fault);
                    Ok(Vec::new())
                }
            }
        });
        let Ok(desk) = desk else {
            self.editor.forget_warnings();
            return Err(with(&path)(ERR_NOMEM));
        };
        self.editor.install(desk, last_id);
        self.dir = dump.dir.into();
        self.known.clear();
        self.marks.clear();
        self.show_names_again();
        read.iter().for_each(|(id, path, stat)| self.know(*id, path, stat));
        let dir = self.dir.clone();
        faults.into_iter().for_each(|fault| self.report(&dir, Err(fault)));
        self.windows().into_iter().for_each(|id| self.remake(id));
        Ok(())
    }

    /// Run the command that makes a window again, if it has one, in place of the window.
    fn remake(&mut self, id: WindowId) {
        let window = self.editor.desk.window(id);
        let own = window.map_or(&b""[..], |window| &window.remake);
        let Ok(bytes) = copied([own, b""]) else { return };
        if bytes.is_empty() {
            return;
        }
        let dir = window.map_or(&b""[..], |window| &window.remake_dir);
        let dir = names::resolve(&self.dir, dir);
        let dir = dir.unwrap_or_else(|_| self.directory(TextId::Tag(id)));
        let count = self.commands().count();
        let text = &bytes[..];
        self.launch(Job { first: None, text, argument: None, own: None, on: None, dir: &dir });
        if self.commands().count() > count && self.editor.is_unsaved(id) == Ok(false) {
            let _ = self.editor.close(id);
        }
    }

    /// The file of a window that was dumped without its text.  For an empty one there may be none.
    fn read_dumped(
        &mut self,
        dir: &str,
        name: &[u8],
        wanted: Wanted,
        files: &mut impl Files,
    ) -> Result<Option<Loaded>, Fault> {
        let path = names::resolve(dir, name).map_err(with(&lossy(name)))?;
        let stat = match files.stat(&path) {
            Err(err) if err.is_not_found() && wanted == Wanted::File(0) => {
                return Ok(None);
            }
            stat => stat.map_err(with(&path))?,
        };
        if stat.is_dir() != (wanted == Wanted::Directory) {
            let why = if stat.is_dir() { "is a directory now" } else { "is no directory now" };
            return Err(with(&path)(why));
        }
        let bytes = self.load(&path, &stat, files).map_err(with(&path))?;
        Ok(Some(Loaded { path, stat, bytes }))
    }

    /// Find out whether a window may write over the file `path`.  It is an error, but only once,
    /// when that is not as the window knows it.
    fn check_known(&mut self, id: WindowId, path: &str, now: &OwnedStat) -> Result<(), Reason> {
        let body = self.editor.body_id(id)?;
        let known = self.known.iter().find(|known| known.body == body && known.path == path);
        let why = match known {
            Some(known) if known.version == Version::of(now) => return Ok(()),
            Some(_) => "not written, as it has changed; Put again to do so",
            None => "not written, as there is such a file; Put again to do so",
        };
        self.know(id, path, now);
        if let Some(known) = self.known.last_mut() {
            known.is_told = true;
        }
        Err(why.into())
    }

    /// Take it that a window may write over the file `path` as it is.
    fn know(&mut self, id: WindowId, path: &str, stat: &OwnedStat) {
        let Session { editor, known, .. } = self;
        let Ok(body) = editor.body_id(id) else { return };
        known.retain(|known| {
            let is_there = editor.desk.bodies.iter().any(|other| other.id == known.body);
            is_there && (known.body != body || known.path != path)
        });
        known.push(Known { body, path: path.into(), version: Version::of(stat), is_told: false });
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
