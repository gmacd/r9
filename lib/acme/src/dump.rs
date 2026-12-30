//! The state of the editor as bytes, which `Dump` writes to a file and `Load` reads.
//!
//! It is lines, each a word and numbers in decimal, and after some of them as many bytes as the
//! last numbers say, each part with a newline after it.  So it is a text when the texts in it are.
//!
//! | Line | What follows | What |
//! |---|---|---|
//! | `acme dump 1` | | the first line, with the version |
//! | `number N` | | one more than that of any dump before, in the home; without the line it is 0 |
//! | `in LEN` | a path | the directory that names without one are in |
//! | `tag FIXED START END LEN` | a text | a tag, and what is selected.  The editor writes the |
//! | | | first `FIXED` bytes.  The first is that at the top, and one is after each column and window |
//! | `columns FIRST` | | the first column that is in sight |
//! | `column WIDTH FIRST ALONE` | | a column, its first window in sight, and 1 if that is alone |
//! | `window HEIGHT TEXT START END ORIGIN` | | a window of the last column, the number of its |
//! | | | text, what is selected there, and the place that it is seen from |
//! | `file LEN` | | a text that was read from the file with the window's name, or saved there |
//! | `directory` | | the names in a directory, as they were read |
//! | `unsaved NAMELEN LEN` | a name, a text | one with changes, and the name that it had before |
//! | `saved NAMELEN LEN` | a name, a text | one without, that is in no file of that name |
//! | `other CHANGED LEN` | a text | one that isn't to be saved, and 1 if it was changed |
//! | `command LEN DIRLEN` | a command, a path | what makes the last window again, instead of its |
//! | | | text, and the directory for that.  Most windows have none |
//! | `end` | | the last line |
//!
//! Texts have the numbers 0, 1 and so on.  The one that a window is the first to have follows after
//! its tag.  Lengths and places are in bytes, sizes in pixels.
//!
//! Whatever isn't so is an error, and so are more than [`MOST`] windows or columns.  A place that
//! is past the end of a text, as a file may be shorter by now, is taken for the end.

use alloc::vec::Vec;
use core::fmt::{self, Write};
use core::ops::Range;

use command::path::PATH_MAX;
use command::{ERR_NOMEM, Error as Reason};
use edittext::NoMemory;

use crate::body::{Body, BodyId};
use crate::desk::{Column, Desk, Window};
use crate::editor::{ColumnId, Editor, TextId, WindowId, copied};
use crate::look::SIDE_MAX;
use crate::pane::Sheet;

/// The first line, by which a dump is known.
pub const HEAD: &[u8] = b"acme dump 1\n";

/// The most columns, and the most windows.
const MOST: usize = 1000;

/// The most bytes, which is what can be read again.
const LARGEST: usize = 256 << 20;

const DAMAGED: &str = "is damaged, or no dump";

/// A tag.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Tag<'a> {
    text: &'a [u8],
    fixed: usize,
    selection: Range<usize>,
}

/// What is known of a text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Content<'a> {
    /// It had so many bytes.
    File(usize),
    Directory,
    Kept {
        file: &'a [u8],
        text: &'a [u8],
        is_unsaved: bool,
    },
    /// One that isn't to be saved, and whether it was changed.
    Other(&'a [u8], bool),
}

struct DumpedColumn<'a> {
    width: usize,
    first: usize,
    is_alone: bool,
    tag: Tag<'a>,
    /// The number of its windows.
    count: usize,
}

struct DumpedWindow<'a> {
    height: usize,
    /// The number of its text.
    text: usize,
    selection: Range<usize>,
    origin: usize,
    tag: Tag<'a>,
    /// The command that makes it again, and the directory for that.
    remake: [&'a [u8]; 2],
}

/// A state that was read, and can be [built](Dump::build).
pub struct Dump<'a> {
    pub dir: &'a str,
    tag: Tag<'a>,
    first: usize,
    columns: Vec<DumpedColumn<'a>>,
    windows: Vec<DumpedWindow<'a>>,
    contents: Vec<Content<'a>>,
}

/// What a text is to have that isn't in the dump.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wanted {
    /// A file, which had so many bytes.
    File(usize),
    Directory,
}

/// What takes a dump, a piece after the other.
type Put<'a> = dyn FnMut(&[u8]) -> Result<(), Reason> + 'a;

struct Out<'a> {
    put: &'a mut Put<'a>,
    /// Why the last line was not taken.
    fault: Option<Reason>,
}

impl Out<'_> {
    fn add(&mut self, bytes: &[u8]) -> Result<(), Reason> {
        (self.put)(bytes)
    }

    fn line(&mut self, line: fmt::Arguments) -> Result<(), Reason> {
        self.write_fmt(line).map_err(|_| self.fault.take().unwrap_or(ERR_NOMEM.into()))?;
        self.add(b"\n")
    }

    fn text(&mut self, pieces: [&[u8]; 2]) -> Result<(), Reason> {
        pieces.into_iter().try_for_each(|piece| self.add(piece))?;
        self.add(b"\n")
    }

    fn tag(
        &mut self,
        text: [&[u8]; 2],
        fixed: usize,
        selection: Range<usize>,
    ) -> Result<(), Reason> {
        let Range { start, end } = selection;
        let len = text[0].len() + text[1].len();
        self.line(format_args!("tag {fixed} {start} {end} {len}"))?;
        self.text(text)
    }

    fn sheet_tag(&mut self, tag: &Sheet) -> Result<(), Reason> {
        let (text, pane) = (tag.text(), tag.pane());
        self.tag(text.slices(0..text.len()), pane.fixed(), pane.selection())
    }

    fn content(&mut self, name: &[u8], body: &Body) -> Result<(), Reason> {
        let (text, file) = (body.sheet.text(), body.file());
        let len = text.len();
        let is_same = name == file && !name.is_empty() && !text.is_changed();
        let is_file = body.is_from_file && is_same && body.is_kept != name.ends_with(b"/");
        let word = match () {
            _ if body.is_unsaved() => "unsaved",
            _ if is_file && !body.is_kept => return self.line(format_args!("directory")),
            _ if !body.is_kept => {
                self.line(format_args!("other {} {len}", u8::from(text.is_changed())))?;
                return self.text(text.slices(0..len));
            }
            _ if is_file => return self.line(format_args!("file {len}")),
            _ => "saved",
        };
        self.line(format_args!("{word} {} {len}", file.len()))?;
        self.text([file, b""])?;
        self.text(text.slices(0..len))
    }
}

impl Write for Out<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.add(text.as_bytes()).map_err(|why| {
            self.fault = Some(why);
            fmt::Error
        })
    }
}

/// The bytes at the start of a dump that have its number.
pub const START: usize = 64;

/// The number of the dump that starts with these bytes, or 0.
pub fn number(start: &[u8]) -> usize {
    let mut reader = Reader(start.strip_prefix(HEAD).unwrap_or_default());
    reader.line_if("number").ok().flatten().map_or(0, |[number]| number)
}

/// What the tag at the top is to say, and what is selected there.
pub type TopTag = (Vec<u8>, Range<usize>);

/// The state of `editor`, whose names are relative to the directory `dir`, with this tag at the
/// top.  It is an error if that couldn't be read again.
pub fn write(editor: &Editor, dir: &str, tag: &TopTag, number: usize) -> Result<Vec<u8>, Reason> {
    let mut bytes = Vec::new();
    write_to(editor, dir, tag, number, &mut |piece| {
        bytes.try_reserve(piece.len()).map_err(|_| ERR_NOMEM)?;
        bytes.extend_from_slice(piece);
        Ok(())
    })?;
    if bytes.len() > LARGEST {
        return Err("too large".into());
    }
    Dump::parse(&bytes)?;
    Ok(bytes)
}

/// Whether [`Dump::parse`] takes a state of `len` bytes of this editor.
pub fn is_loadable(editor: &Editor, len: usize) -> bool {
    let desk = &editor.desk;
    len <= LARGEST && desk.windows().count() <= MOST && desk.columns.sizes().count() <= MOST
}

/// Give the state to `put`, which needs little memory.
pub fn write_to(
    editor: &Editor,
    dir: &str,
    (tag, selection): &TopTag,
    number: usize,
    put: &mut Put,
) -> Result<(), Reason> {
    let desk = &editor.desk;
    let mut put = |piece: &[u8]| put(piece);
    let mut out = Out { put: &mut put, fault: None };
    let mut numbers: Vec<BodyId> = Vec::new();
    numbers.try_reserve_exact(desk.windows().count()).map_err(|_| ERR_NOMEM)?;
    out.add(HEAD)?;
    out.line(format_args!("number {number}"))?;
    out.line(format_args!("in {}", dir.len()))?;
    out.text([dir.as_bytes(), b""])?;
    out.tag([tag, b""], 0, selection.clone())?;
    out.line(format_args!("columns {}", desk.columns.first()))?;
    for (column, width) in desk.columns.sizes() {
        let windows = &column.windows;
        let (first, is_alone) = (windows.first(), u8::from(windows.is_alone()));
        out.line(format_args!("column {width} {first} {is_alone}"))?;
        out.sheet_tag(&column.tag)?;
        for (window, height) in windows.sizes() {
            let Ok(body) = desk.bodies.of(window.id) else { continue };
            let Ok(pane) = desk.bodies.pane(window.id) else { continue };
            let held = numbers.iter().position(|&id| id == body.id);
            let number = held.unwrap_or(numbers.len());
            let (Range { start, end }, origin) = (pane.selection(), pane.asked());
            out.line(format_args!("window {height} {number} {start} {end} {origin}"))?;
            out.sheet_tag(&window.tag)?;
            if held.is_none() {
                numbers.push(body.id);
                out.content(&copied(window.name()).map_err(|_| ERR_NOMEM)?, body)?;
            }
            let (command, dir) = (&window.remake[..], &window.remake_dir[..]);
            if !command.is_empty() {
                out.line(format_args!("command {} {}", command.len(), dir.len()))?;
                out.text([command, b""])?;
                out.text([dir, b""])?;
            }
        }
    }
    out.line(format_args!("end"))
}

/// What is left of the bytes of a dump.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    /// The numbers of the next line, if it is one with this word.
    fn line_if<const N: usize>(&mut self, word: &str) -> Result<Option<[usize; N]>, Reason> {
        let end = self.0.iter().position(|&byte| byte == b'\n').ok_or(DAMAGED)?;
        let mut parts = self.0[..end].split(|&byte| byte == b' ');
        if parts.next() != Some(word.as_bytes()) {
            return Ok(None);
        }
        let mut numbers = [0; N];
        for number in &mut numbers {
            *number = parts.next().and_then(parsed).ok_or(DAMAGED)?;
        }
        if parts.next().is_some() {
            return Err(DAMAGED.into());
        }
        self.0 = &self.0[end + 1..];
        Ok(Some(numbers))
    }

    fn line<const N: usize>(&mut self, word: &str) -> Result<[usize; N], Reason> {
        Ok(self.line_if(word)?.ok_or(DAMAGED)?)
    }

    /// The next `len` bytes, which a newline follows.
    fn bytes(&mut self, len: usize) -> Result<&'a [u8], Reason> {
        let (bytes, rest) = self.0.split_at_checked(len).ok_or(DAMAGED)?;
        self.0 = rest.strip_prefix(b"\n").ok_or(DAMAGED)?;
        Ok(bytes)
    }

    fn tag(&mut self) -> Result<Tag<'a>, Reason> {
        let [fixed, start, end, len] = self.line("tag")?;
        if fixed > len {
            return Err(DAMAGED.into());
        }
        Ok(Tag { text: self.bytes(len)?, fixed, selection: start..end })
    }

    fn content(&mut self) -> Result<Content<'a>, Reason> {
        if let Some([len]) = self.line_if("file")? {
            return Ok(Content::File(len));
        }
        if let Some([]) = self.line_if("directory")? {
            return Ok(Content::Directory);
        }
        if let Some([changed, len]) = self.line_if("other")? {
            let text = self.bytes(len)?;
            return if changed > 1 {
                Err(DAMAGED.into())
            } else {
                Ok(Content::Other(text, changed > 0))
            };
        }
        let unsaved = self.line_if("unsaved")?;
        let is_unsaved = unsaved.is_some();
        let [name, len] = unsaved.map_or_else(|| self.line("saved"), Ok)?;
        Ok(Content::Kept { file: self.bytes(name)?, text: self.bytes(len)?, is_unsaved })
    }
}

fn parsed(digits: &[u8]) -> Option<usize> {
    let is_number = digits.iter().all(u8::is_ascii_digit);
    core::str::from_utf8(digits).ok().filter(|_| is_number)?.parse().ok()
}

/// Add to a list that has at most [`MOST`].
fn push<T>(list: &mut Vec<T>, new: T) -> Result<(), Reason> {
    if list.len() >= MOST {
        return Err("has too many windows".into());
    }
    list.try_reserve(1).map_err(|_| ERR_NOMEM)?;
    list.push(new);
    Ok(())
}

/// Whether the number of the first in sight, of so many, can be right.
fn is_first(first: usize, count: usize) -> bool {
    first < count.max(1)
}

impl<'a> Dump<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Dump<'a>, Reason> {
        let mut reader = Reader(bytes.strip_prefix(HEAD).ok_or(DAMAGED)?);
        reader.line_if::<1>("number")?;
        let [len] = reader.line("in")?;
        let dir = core::str::from_utf8(reader.bytes(len)?).map_err(|_| DAMAGED)?;
        if !dir.starts_with(['/', '#']) || dir.contains(char::is_control) || len > PATH_MAX {
            return Err(DAMAGED.into());
        }
        let tag = reader.tag()?;
        let [first] = reader.line("columns")?;
        let (mut columns, mut windows, mut contents) = (Vec::new(), Vec::new(), Vec::new());
        while let Some([width, first, alone]) = reader.line_if("column")? {
            let before = windows.len();
            let tag = reader.tag()?;
            while let Some([height, text, start, end, origin]) = reader.line_if("window")? {
                let selection = start..end;
                let tag = reader.tag()?;
                if text > contents.len() || height > SIDE_MAX {
                    return Err(DAMAGED.into());
                }
                if text == contents.len() {
                    push(&mut contents, reader.content()?)?;
                }
                let remake = match reader.line_if("command")? {
                    Some([len, dir]) => [reader.bytes(len)?, reader.bytes(dir)?],
                    None => [&b""[..]; 2],
                };
                let window = DumpedWindow { height, text, selection, origin, tag, remake };
                push(&mut windows, window)?;
            }
            let count = windows.len() - before;
            if width > SIDE_MAX || alone > usize::from(count > 0) || !is_first(first, count) {
                return Err(DAMAGED.into());
            }
            push(&mut columns, DumpedColumn { width, first, is_alone: alone > 0, tag, count })?;
        }
        let [] = reader.line("end")?;
        if !is_first(first, columns.len()) || !reader.0.is_empty() {
            return Err(DAMAGED.into());
        }
        Ok(Dump { dir, tag, first, columns, windows, contents })
    }

    /// Build the columns and windows, with numbers from after `last_id` on, which is then the last
    /// of these.  `load` is given each window whose text isn't here, its name and what it is, and
    /// returns the text.
    pub fn build(
        &self,
        last_id: &mut u64,
        mut load: impl FnMut(WindowId, &[u8], Wanted) -> Result<Vec<u8>, NoMemory>,
    ) -> Result<Desk, NoMemory> {
        let mut next_id = || {
            *last_id += 1;
            *last_id
        };
        let mut desk = Desk::new(self.tag.text)?;
        select(&mut desk, TextId::Screen, &self.tag.selection);
        let mut firsts: Vec<WindowId> = Vec::new();
        firsts.try_reserve_exact(self.contents.len())?;
        let mut windows = self.windows.iter();
        for dumped in &self.columns {
            let id = ColumnId(next_id());
            desk.push_column(Column::new(id, dumped.tag.text)?, dumped.width as i32)?;
            select(&mut desk, TextId::Column(id), &dumped.tag.selection);
            for dumped in windows.by_ref().take(dumped.count) {
                let id = WindowId(next_id());
                let DumpedWindow { tag, .. } = dumped;
                let mut window = Window::new(id, copied([tag.text, b""])?, tag.fixed)?;
                window.remake = copied([dumped.remake[0], b""])?;
                window.remake_dir = copied([dumped.remake[1], b""])?;
                let first = firsts.get(dumped.text).copied();
                let body = match first {
                    Some(_) => None,
                    None => {
                        firsts.push(id);
                        let name = copied(window.name())?;
                        let content = self.contents[dumped.text];
                        Some(body(id, &name, content, &mut load)?)
                    }
                };
                desk.push_window(window, dumped.height as i32, body, first)?;
                select(&mut desk, TextId::Tag(id), &tag.selection);
                select(&mut desk, TextId::Body(id), &dumped.selection);
                if let Ok(mut pane) = desk.pane_mut(TextId::Body(id)) {
                    let origin = pane.text().floor(dumped.origin);
                    pane.set_origin(origin);
                }
            }
            desk.show_from(id, dumped.first, dumped.is_alone);
        }
        desk.columns.set_first(self.first);
        Ok(desk)
    }
}

fn select(desk: &mut Desk, id: TextId, selection: &Range<usize>) {
    if let Ok(mut pane) = desk.pane_mut(id) {
        pane.select(selection.clone());
    }
}

/// The body of the window `id`.
fn body(
    id: WindowId,
    name: &[u8],
    content: Content,
    load: &mut impl FnMut(WindowId, &[u8], Wanted) -> Result<Vec<u8>, NoMemory>,
) -> Result<Body, NoMemory> {
    let bytes = match content {
        Content::File(len) => load(id, name, Wanted::File(len))?,
        Content::Directory => load(id, name, Wanted::Directory)?,
        Content::Kept { text, .. } | Content::Other(text, _) => copied([text, b""])?,
    };
    let mut body = Body::new(id, name, bytes)?;
    body.is_kept = matches!(content, Content::File(_) | Content::Kept { .. });
    body.is_from_file = matches!(content, Content::File(_) | Content::Directory);
    if let Content::Kept { file, .. } = content {
        body.set_file(copied([file, b""])?);
    }
    if let Content::Kept { is_unsaved: true, .. } | Content::Other(_, true) = content {
        body.sheet.text_mut().mark_saved(None);
    }
    Ok(body)
}

#[cfg(test)]
pub mod tests;
