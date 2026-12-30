//! `diff`: a smallest set of lines to change to make one file of another.
//!
//! The lines are numbered, equal ones alike, and those that only one file has are put aside, as they
//! can't be kept.  The rest is compared by the algorithm of E. Myers, "An O(ND) Difference
//! Algorithm and Its Variations", in the variant that needs memory in proportion to the lines: it looks
//! for a point in the middle of a shortest way from both ends, and then does both halves.

use alloc::borrow::Cow;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;
use core::ops::Range;

use command::{ERR_NOMEM, Error, Flags};

/// The lines around a change that are shown with it.
const CONTEXT: usize = 3;

/// How much of a file is looked at to see whether it is text.
const LOOK: usize = 8192;

/// How the changes are printed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    Plain,
    /// With the names of the files.
    Named,
    /// As a script for `ed`.
    Script,
    /// As a script from the first line on.
    Forward,
    Context,
    /// With the whole file as context.
    Whole,
    Unified,
}

/// Which white space makes no difference.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Blanks {
    Kept,
    /// How much there is, and any at the end of a line.
    Squeezed,
    Ignored,
}

/// What the command line asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Options {
    pub form: Form,
    pub blanks: Blanks,
    pub is_recursive: bool,
    /// Whether the names of the files come before their changes.
    pub has_header: bool,
}

impl Options {
    /// The options and the files of the command line `args`, of which there are two or more, or
    /// `None` when it is wrong.
    pub fn parse<'a>(args: impl Iterator<Item = &'a str>) -> Option<(Options, Vec<&'a str>)> {
        let mut flags = Flags::new(args);
        let mut options = Options {
            form: Form::Plain,
            blanks: Blanks::Kept,
            is_recursive: false,
            has_header: false,
        };
        while let Some(flag) = flags.next_flag() {
            match flag {
                'n' => options.form = Form::Named,
                'e' => options.form = Form::Script,
                'f' => options.form = Form::Forward,
                'c' => options.form = Form::Context,
                'a' => options.form = Form::Whole,
                'u' => options.form = Form::Unified,
                'b' if options.blanks == Blanks::Ignored => {}
                'b' => options.blanks = Blanks::Squeezed,
                'w' => options.blanks = Blanks::Ignored,
                'r' => options.is_recursive = true,
                'm' => options.has_header = true,
                _ => return None,
            }
        }
        let files: Vec<&str> = flags.operands().collect();
        options.has_header |= files.len() > 2;
        (files.len() >= 2).then_some((options, files))
    }

    /// The line that comes before the changes of two files.
    pub fn header(&self, names: [&str; 2]) -> String {
        let form = match self.form {
            Form::Plain => "",
            Form::Named => "-n ",
            Form::Script => "-e ",
            Form::Forward => "-f ",
            Form::Context => "-c ",
            Form::Whole => "-a ",
            Form::Unified => "-u ",
        };
        let mut line = String::from("diff ");
        line.extend([form, names[0], " ", names[1], "\n"]);
        line
    }
}

/// Whether a file that starts with `bytes` is text.
pub fn is_text(bytes: &[u8]) -> bool {
    let start = &bytes[..bytes.len().min(LOOK)];
    let is_valid = match core::str::from_utf8(start) {
        Ok(_) => true,
        Err(error) => error.error_len().is_none() && start.len() < bytes.len(),
    };
    is_valid && !start.contains(&0)
}

/// The lines of `text` without their newlines, of which the last one may have none.
pub fn lines(text: &[u8]) -> Result<Vec<&[u8]>, Error> {
    let mut lines = Vec::new();
    if text.is_empty() {
        return Ok(lines);
    }
    let split = || text.strip_suffix(b"\n").unwrap_or(text).split(|&byte| byte == b'\n');
    reserve(&mut lines, split().count())?;
    lines.extend(split());
    Ok(lines)
}

fn reserve<T>(vec: &mut Vec<T>, len: usize) -> Result<(), Error> {
    vec.try_reserve_exact(len).map_err(|_| ERR_NOMEM.into())
}

fn filled<T: Clone>(value: T, len: usize) -> Result<Vec<T>, Error> {
    let mut vec = Vec::new();
    reserve(&mut vec, len)?;
    vec.resize(len, value);
    Ok(vec)
}

/// Lines of the first file that become lines of the second, both counted from 0.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Change {
    pub old: Range<usize>,
    pub new: Range<usize>,
}

/// The fewest changes that make the lines `new` of the lines `old`, in their order.
pub fn changes(old: &[&[u8]], new: &[&[u8]], blanks: Blanks) -> Result<Vec<Change>, Error> {
    let [old, new] = numbered([old, new], blanks)?;
    let mut is_changed = [filled(true, old.len())?, filled(true, new.len())?];
    let mut kept = [Vec::new(), Vec::new()];
    for (kept, numbers) in kept.iter_mut().zip([&old, &new]) {
        reserve(kept, numbers.len())?;
        kept.extend(numbers.iter().enumerate().filter_map(|(at, number)| Some((at, (*number)?))));
    }
    let len = kept[0].len() + kept[1].len() + 3;
    let mut search = Search {
        is_changed: &mut is_changed,
        forward: filled(NOWHERE, len)?,
        backward: filled(NOWHERE, len)?,
    };
    search.compare(&kept[0], &kept[1]);

    let mut changes: Vec<Change> = Vec::new();
    let (mut a, mut b) = (0, 0);
    while a < old.len() || b < new.len() {
        let (first_a, first_b) = (a, b);
        while is_changed[0].get(a).is_some_and(|&is_changed| is_changed) {
            a += 1;
        }
        while is_changed[1].get(b).is_some_and(|&is_changed| is_changed) {
            b += 1;
        }
        if (first_a, first_b) != (a, b) {
            changes.try_reserve(1).map_err(|_| ERR_NOMEM)?;
            changes.push(Change { old: first_a..a, new: first_b..b });
        } else {
            a += 1;
            b += 1;
        }
    }
    Ok(changes)
}

/// The number of each line, which equal ones share, or `None` for a line that only one of the
/// files has.
fn numbered(files: [&[&[u8]]; 2], blanks: Blanks) -> Result<[Vec<Option<u32>>; 2], Error> {
    let mut all: Vec<(Cow<[u8]>, usize, usize)> = Vec::new();
    reserve(&mut all, files[0].len() + files[1].len())?;
    for (file, lines) in files.into_iter().enumerate() {
        all.extend(lines.iter().enumerate().map(|(at, line)| (key(line, blanks), file, at)));
    }
    all.sort_unstable();
    let mut numbers = [filled(None, files[0].len())?, filled(None, files[1].len())?];
    for (number, equal) in (0..).zip(all.chunk_by(|a, b| a.0 == b.0)) {
        if equal[0].1 != equal[equal.len() - 1].1 {
            equal.iter().for_each(|&(_, file, at)| numbers[file][at] = Some(number));
        }
    }
    Ok(numbers)
}

/// What of a line is compared.
fn key(line: &[u8], blanks: Blanks) -> Cow<'_, [u8]> {
    let is_blank = |byte: &u8| matches!(byte, b' ' | b'\t');
    let is_space = |byte: &u8| byte.is_ascii_whitespace() || *byte == b'\x0b';
    match blanks {
        Blanks::Ignored if line.iter().any(is_space) => {
            line.iter().copied().filter(|byte| !is_space(byte)).collect()
        }
        Blanks::Squeezed if line.iter().any(is_blank) => {
            let len = line.iter().rposition(|byte| !is_blank(byte)).map_or(0, |last| last + 1);
            let mut runs = line[..len].iter().enumerate();
            let runs = runs
                .by_ref()
                .filter(|&(at, byte)| !is_blank(byte) || at == 0 || !is_blank(&line[at - 1]));
            runs.map(|(_, byte)| if is_blank(byte) { b' ' } else { *byte }).collect()
        }
        _ => line.into(),
    }
}

/// A line's place in its file, and its number.
type Numbered = (usize, u32);

/// The way on a diagonal on which there is none.
const NOWHERE: isize = -1;

/// The search for the lines that stay.
struct Search<'a> {
    /// Whether each line of the two files is changed.
    is_changed: &'a mut [Vec<bool>; 2],
    /// How far the ways from the start get on each diagonal, and those from the end.
    forward: Vec<isize>,
    backward: Vec<isize>,
}

impl Search<'_> {
    /// Find which lines of `old` and `new` stay.
    fn compare(&mut self, mut old: &[Numbered], mut new: &[Numbered]) {
        while let ([(a, first), old_rest @ ..], [(b, second), new_rest @ ..]) = (old, new)
            && first == second
        {
            self.keep(*a, *b);
            (old, new) = (old_rest, new_rest);
        }
        while let ([old_rest @ .., (a, first)], [new_rest @ .., (b, second)]) = (old, new)
            && first == second
        {
            self.keep(*a, *b);
            (old, new) = (old_rest, new_rest);
        }
        if !old.is_empty() && !new.is_empty() {
            let (x, y) = self.middle(old, new);
            self.compare(&old[..x], &new[..y]);
            self.compare(&old[x..], &new[y..]);
        }
    }

    fn keep(&mut self, a: usize, b: usize) {
        self.is_changed[0][a] = false;
        self.is_changed[1][b] = false;
    }

    /// A point on a shortest way, as a count of lines of each, with a change on both of its
    /// sides.  The lines at both ends differ.
    ///
    /// The diagonal `k` has the points at which `k` more lines of `old` than of `new` are used.
    /// The ways from the end are those from the start of both in reverse.
    fn middle(&mut self, old: &[Numbered], new: &[Numbered]) -> (usize, usize) {
        let (n, m) = (old.len(), new.len());
        let (width, height) = (n as isize, m as isize);
        let delta = width - height;
        let place = |k: isize| (k + height + 1) as usize;
        self.forward[..n + m + 3].fill(NOWHERE);
        self.backward[..n + m + 3].fill(NOWHERE);
        let same = |x: usize, y: usize| old[x].1 == new[y].1;
        let same_back = |x: usize, y: usize| old[n - 1 - x].1 == new[m - 1 - y].1;
        for changes in 0.. {
            let first = -changes + 2 * (changes - height).max(0);
            let last = changes - 2 * (changes - width).max(0);
            for k in (first..=last).step_by(2) {
                let x = advance(&mut self.forward, place(k), k, (width, height), same);
                let other = delta - k;
                let is_met = delta % 2 != 0 && x != NOWHERE && other.abs() < changes;
                if is_met && meets(&self.backward, place(other), x, width) {
                    return (x as usize, (x - k) as usize);
                }
            }
            for k in (first..=last).step_by(2) {
                let x = advance(&mut self.backward, place(k), k, (width, height), same_back);
                let other = delta - k;
                let is_met = delta % 2 == 0 && x != NOWHERE && other.abs() <= changes;
                if is_met && meets(&self.forward, place(other), x, width) {
                    return ((width - x) as usize, (height - (x - k)) as usize);
                }
            }
        }
        (n, 0)
    }
}

/// Whether the way at `place` from the other end gets to where one is that used `x` lines.
fn meets(ways: &[isize], place: usize, x: isize, width: isize) -> bool {
    ways[place] != NOWHERE && ways[place] + x >= width
}

/// Go one change further to the diagonal `k`, from the one beside it that gets furthest, and on
/// along it as long as the lines are the `same`.  Return how many lines of the first are used then.
fn advance(
    ways: &mut [isize],
    place: usize,
    k: isize,
    (width, height): (isize, isize),
    same: impl Fn(usize, usize) -> bool,
) -> isize {
    let (left, right) = (ways[place - 1], ways[place + 1]);
    let is_start = left == NOWHERE && right == NOWHERE && k == 0;
    let across = if left != NOWHERE && left < width { left + 1 } else { NOWHERE };
    let down = if right != NOWHERE && right - k <= height { right } else { NOWHERE };
    let mut x = if is_start { 0 } else { across.max(down) };
    while x != NOWHERE && x < width && x - k < height && same(x as usize, (x - k) as usize) {
        x += 1;
    }
    ways[place] = x;
    x
}

/// Two files, and what is to change.
pub struct Printer<'a> {
    pub names: [&'a str; 2],
    pub old: &'a [&'a [u8]],
    pub new: &'a [&'a [u8]],
    pub changes: &'a [Change],
}

impl Printer<'_> {
    /// Give `write` the changes in `form`, in pieces.
    pub fn print(&self, form: Form, write: &mut impl FnMut(&[u8])) {
        match form {
            Form::Script => self.changes.iter().rev().for_each(|change| {
                self.script(change, [&numbers(&change.old, ","), verb(change)], write);
            }),
            Form::Forward => self.changes.iter().for_each(|change| {
                self.script(change, [verb(change), &numbers(&change.old, " ")], write);
            }),
            Form::Plain | Form::Named => {
                self.changes.iter().for_each(|change| self.plain(change, form, write));
            }
            Form::Context | Form::Whole | Form::Unified => self.groups(form, write),
        }
    }

    fn plain(&self, change: &Change, form: Form, write: &mut impl FnMut(&[u8])) {
        let (old, new) = (numbers(&change.old, ","), numbers(&change.new, ","));
        let verb = verb(change);
        let mut line = String::new();
        if form == Form::Named {
            line.extend([self.names[0], ":", &old, " ", verb, " ", self.names[1], ":", &new]);
        } else {
            line.extend([&old, verb, &new]);
        }
        line.push('\n');
        write(line.as_bytes());
        print_lines("< ", &self.old[change.old.clone()], write);
        if verb == "c" {
            write(b"---\n");
        }
        print_lines("> ", &self.new[change.new.clone()], write);
    }

    fn script(&self, change: &Change, command: [&str; 2], write: &mut impl FnMut(&[u8])) {
        command.iter().for_each(|part| write(part.as_bytes()));
        write(b"\n");
        if !change.new.is_empty() {
            print_lines("", &self.new[change.new.clone()], write);
            write(b".\n");
        }
    }

    /// Print the changes with the lines around them, several together where these overlap.
    fn groups(&self, form: Form, write: &mut impl FnMut(&[u8])) {
        let context = if form == Form::Whole { usize::MAX } else { CONTEXT };
        let is_near = |a: &Change, b: &Change| b.old.start - a.old.end < context.saturating_mul(2);
        let [same, removed, added] =
            if form == Form::Unified { [" ", "-", "+"] } else { ["  ", "- ", "+ "] };
        if form == Form::Unified && !self.changes.is_empty() {
            let mut line = String::new();
            line.extend(["--- ", self.names[0], "\n+++ ", self.names[1], "\n"]);
            write(line.as_bytes());
        }
        for group in self.changes.chunk_by(is_near) {
            let (first, last) = (&group[0], &group[group.len() - 1]);
            let before = first.old.start.min(context);
            let after = (self.old.len() - last.old.end).min(context);
            let old = first.old.start - before..last.old.end + after;
            let new = first.new.start - before..last.new.end + after;
            let mut line = String::new();
            if form == Form::Unified {
                let [a, b] = [&old, &new].map(first_line);
                let _ = writeln!(line, "@@ -{a},{} +{b},{} @@", old.len(), new.len());
            } else {
                let [a, b] = [&old, &new].map(|range| numbers(range, ","));
                line.extend([self.names[0], ":", &a, " - ", self.names[1], ":", &b, "\n"]);
            }
            write(line.as_bytes());
            let mut at = old.start;
            for change in group {
                print_lines(same, &self.old[at..change.old.start], write);
                print_lines(removed, &self.old[change.old.clone()], write);
                print_lines(added, &self.new[change.new.clone()], write);
                at = change.old.end;
            }
            print_lines(same, &self.old[at..old.end], write);
        }
    }
}

fn print_lines(prefix: &str, lines: &[&[u8]], write: &mut impl FnMut(&[u8])) {
    for line in lines {
        write(prefix.as_bytes());
        write(line);
        write(b"\n");
    }
}

/// What a change does: `a` adds, `d` deletes and `c` changes lines.
fn verb(change: &Change) -> &'static str {
    match (change.old.is_empty(), change.new.is_empty()) {
        (true, _) => "a",
        (_, true) => "d",
        _ => "c",
    }
}

/// The number, from 1, of the first line of `range`, or of the line before it when it is empty.
fn first_line(range: &Range<usize>) -> usize {
    range.start + usize::from(!range.is_empty())
}

/// The numbers of the first and the last line of `range`, or one when they are the same.
fn numbers(range: &Range<usize>, separator: &str) -> String {
    let mut text = String::new();
    let _ = write!(text, "{}", first_line(range));
    if range.len() > 1 {
        let _ = write!(text, "{separator}{}", range.end);
    }
    text
}
