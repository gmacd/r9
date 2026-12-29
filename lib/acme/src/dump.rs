//! The state of the editor as bytes, which `Dump` writes to a file and `Load` reads.
//!
//! It is lines, each a word and numbers in decimal, and after some of them as many bytes as the
//! last numbers say, each part with a newline after it.  So it is a text when the texts in it are.
//!
//! | Line | What follows | What |
//! |---|---|---|
//! | `acme dump 1` | | the first line, with the version |
//! | `in LEN` | a path | the directory that names without one are in |
//! | `tag FIXED START END LEN` | a text | a tag, what is selected, and how much of it the editor writes: first that at the top, and then one after each `column` and `window` |
//! | `columns FIRST` | | the first column that is in sight |
//! | `column WIDTH FIRST ALONE` | | a column, its first window in sight, and 1 if that is alone |
//! | `window HEIGHT TEXT START END ORIGIN` | | a window of the last column, the number of its text, what is selected there, and the place that it is seen from |
//! | `file LEN` | | a text without changes, which is in the file with the window's name |
//! | `directory` | | the names in a directory |
//! | `unsaved NAMELEN LEN` | a name, a text | a text with changes, and the name that it was opened or saved with |
//! | `saved NAMELEN LEN` | a name, a text | one without, that is in no file with the window's name |
//! | `other LEN` | a text | one that isn't to be saved |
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
    Other(&'a [u8]),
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

/// Bytes that grow as far as there is memory.
struct Out(Vec<u8>);

impl Out {
    fn add(&mut self, bytes: &[u8]) -> Result<(), NoMemory> {
        self.0.try_reserve(bytes.len())?;
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    fn line(&mut self, line: fmt::Arguments) -> Result<(), NoMemory> {
        self.write_fmt(line).map_err(|_| NoMemory)?;
        self.add(b"\n")
    }

    fn text(&mut self, pieces: [&[u8]; 2]) -> Result<(), NoMemory> {
        pieces.into_iter().try_for_each(|piece| self.add(piece))?;
        self.add(b"\n")
    }

    fn tag(
        &mut self,
        text: [&[u8]; 2],
        fixed: usize,
        selection: Range<usize>,
    ) -> Result<(), NoMemory> {
        let Range { start, end } = selection;
        let len = text[0].len() + text[1].len();
        self.line(format_args!("tag {fixed} {start} {end} {len}"))?;
        self.text(text)
    }

    fn sheet_tag(&mut self, tag: &Sheet) -> Result<(), NoMemory> {
        let (text, pane) = (tag.text(), tag.pane());
        self.tag(text.slices(0..text.len()), pane.fixed(), pane.selection())
    }

    fn content(&mut self, name: &[u8], body: &Body) -> Result<(), NoMemory> {
        let (text, file) = (body.sheet.text(), body.file());
        let len = text.len();
        let word = match () {
            _ if body.is_unsaved() => "unsaved",
            _ if !body.is_kept && name.ends_with(b"/") => {
                return self.line(format_args!("directory"));
            }
            _ if !body.is_kept => {
                self.line(format_args!("other {len}"))?;
                return self.text(text.slices(0..len));
            }
            _ if name == file && !name.is_empty() => {
                return self.line(format_args!("file {len}"));
            }
            _ => "saved",
        };
        self.line(format_args!("{word} {} {len}", file.len()))?;
        self.text([file, b""])?;
        self.text(text.slices(0..len))
    }
}

impl Write for Out {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.add(text.as_bytes()).map_err(|_| fmt::Error)
    }
}

/// The state of `editor`, whose names are relative to the directory `dir`.  The tag at the top is
/// given as it is to be, with what is selected there.  It is an error if that couldn't be read
/// again.
pub fn write(editor: &Editor, dir: &str, tag: (Vec<u8>, Range<usize>)) -> Result<Vec<u8>, Reason> {
    let desk = &editor.desk;
    let mut out = Out(Vec::new());
    let mut numbers: Vec<BodyId> = Vec::new();
    numbers.try_reserve_exact(desk.windows().count()).map_err(|_| ERR_NOMEM)?;
    let mut write = || {
        out.add(HEAD)?;
        out.line(format_args!("in {}", dir.len()))?;
        out.text([dir.as_bytes(), b""])?;
        out.tag([&tag.0, b""], 0, tag.1.clone())?;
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
                    out.content(&copied(window.name())?, body)?;
                }
            }
        }
        out.line(format_args!("end"))
    };
    write().map_err(|_: NoMemory| ERR_NOMEM)?;
    if out.0.len() > LARGEST {
        return Err("too large".into());
    }
    Dump::parse(&out.0)?;
    Ok(out.0)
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
        if let Some([len]) = self.line_if("other")? {
            return Ok(Content::Other(self.bytes(len)?));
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
                push(&mut windows, DumpedWindow { height, text, selection, origin, tag })?;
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
                let window = Window::new(id, copied([tag.text, b""])?, tag.fixed)?;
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
        Content::Kept { text, .. } | Content::Other(text) => copied([text, b""])?,
    };
    let mut body = Body::new(id, name, bytes)?;
    body.is_kept = matches!(content, Content::File(_) | Content::Kept { .. });
    if let Content::Kept { file, is_unsaved, .. } = content {
        body.set_file(copied([file, b""])?);
        if is_unsaved {
            body.sheet.text_mut().mark_saved(None);
        }
    }
    Ok(body)
}

#[cfg(test)]
pub mod tests;
