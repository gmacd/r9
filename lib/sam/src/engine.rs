//! Running commands.

use alloc::vec::Vec;
use core::ops::Range;

use edittext::{Address, Batch, Patterns};
use regexp::{Match, Regexp, substitute};

use crate::parse::{Kind, Node, Parser, Place, Program, Seek, Side, copied};
use crate::{Error, Failure, FileCommand, MAX_FILES, MAX_OUTPUT, Shell, Windows};

/// The work for all commands, as [`Regexp::find_within`] counts it.
const WORK: u64 = if cfg!(all(test, debug_assertions)) { 100_000_000 } else { 2_000_000_000 };

/// The work of a command, but for its searches.
const STEP: u64 = 64;

/// The work of counting lines or characters, which is 1 more for so many bytes of the text.
const COUNT: u64 = 2000;
const PER_BYTES: u64 = 4096;

/// The work of reading or writing a file, and that for each byte, up to a half of all.
const FILE: u64 = WORK / MAX_FILES as u64;
const FILE_BYTE: u64 = 16;

/// A file that a command read.
struct Fetched<I> {
    id: I,
    node: usize,
    bytes: Vec<u8>,
}

/// What the commands do in one window.
struct State<I> {
    id: I,
    /// Dot, in the text without the changes of `batch`.
    dot: Range<usize>,
    /// The changes that made what is dot.
    own: Range<usize>,
    is_dot_new: bool,
    mark: Option<Range<usize>>,
    is_mark_new: bool,
    /// The changes of the command that is run.
    batch: Batch,
    /// The most bytes that they may put in.
    limit: usize,
    /// Whether the text was changed since what can't be taken back.
    is_changed: bool,
}

struct Engine<'a, W: Windows> {
    source: &'a [u8],
    nodes: &'a [Node],
    regexps: &'a [Regexp],
    texts: &'a [u8],
    seeks: Vec<Seek>,
    windows: &'a mut W,
    states: Vec<State<W::Id>>,
    /// What was read for the window at hand, by the command of the first level that is run.
    fetched: Vec<Fetched<W::Id>>,
    work: u64,
    out: &'a mut Vec<u8>,
    /// The command that is run.
    node: usize,
}

/// Do the commands of `source` on the window `id`, and print to `out`, also before an error.  An
/// empty expression at the start is the last of `patterns`, which then has the last of these.
///
/// A program to run is returned, and nothing is done for that.
pub fn run<W: Windows>(
    source: &[u8],
    windows: &mut W,
    id: Option<W::Id>,
    patterns: &mut Patterns,
    out: &mut Vec<u8>,
) -> Result<Option<Shell<W::Id>>, Failure<W::Error>> {
    let last = copied(patterns.last()).map_err(|why| Failure { at: 0, why: why.into() })?;
    let mut parser = Parser::new(source, &last);
    let parsed = parser.parse().and_then(|(program, last)| {
        patterns.set_last(last)?;
        Ok(program)
    });
    let Program { nodes, regexps, seeks, texts } =
        parsed.map_err(|why| Failure { at: parser.begun, why: why.into() })?;
    let mut engine = Engine {
        source,
        nodes: &nodes,
        regexps: &regexps,
        texts: &texts,
        seeks,
        windows,
        states: Vec::new(),
        fetched: Vec::new(),
        work: WORK,
        out,
        node: 0,
    };
    let done = engine.run_all(id);
    if done.is_err() {
        engine.take_back();
    }
    done.map_err(|why| Failure { at: nodes.get(engine.node).map_or(0, |node| node.at), why })
}

type Done<W> = Result<(), <W as Windows>::Error>;

impl<'a, W: Windows> Engine<'a, W> {
    fn run_all(&mut self, id: Option<W::Id>) -> Result<Option<Shell<W::Id>>, W::Error> {
        let mut here = id.map(|id| self.enter(id)).transpose()?;
        if let [Node { address, kind: Kind::Shell { first, line }, .. }] = self.nodes {
            let state = here.ok_or(Error::NoWindow)?;
            let range = self.range(state, address.as_ref())?;
            let window = self.states[state].id;
            return Ok(Some(Shell { window, range, first: *first, line: line.clone() }));
        }
        let mut node = 0;
        while node < self.nodes.len() {
            here = self.exec(node, here)?;
            self.apply()?;
            self.fetched.clear();
            node = self.nodes[node].end;
        }
        self.finish(here)?;
        Ok(None)
    }

    /// The state of a window.
    fn enter(&mut self, id: W::Id) -> Result<usize, W::Error> {
        if let Some(at) = self.states.iter().position(|state| state.id == id) {
            return Ok(at);
        }
        let limit = self.windows.text(id)?.history_limit();
        let state = State {
            id,
            dot: self.windows.dot(id)?,
            own: 0..0,
            is_dot_new: false,
            mark: self.windows.mark(id),
            is_mark_new: false,
            batch: Batch::default(),
            limit,
            is_changed: false,
        };
        self.states.try_reserve(1).map_err(|_| Error::NoMemory)?;
        self.states.push(state);
        Ok(self.states.len() - 1)
    }

    /// Make the changes of a command.
    fn apply(&mut self) -> Done<W> {
        for state in self.states.iter().filter(|state| !state.batch.is_empty()) {
            if !self.windows.text(state.id)?.could_undo_all(&state.batch) {
                return Err(Error::TooLarge.into());
            }
        }
        for state in self.states.iter_mut().filter(|state| !state.batch.is_empty()) {
            self.windows.change(state.id, &state.batch, !state.is_changed)?;
            state.is_changed = true;
            state.dot = state.batch.landing(state.dot.clone(), state.own.clone());
            let count = state.batch.len();
            state.mark = state.mark.take().map(|mark| state.batch.landing(mark, count..count));
            state.batch.clear();
        }
        Ok(())
    }

    /// Take back all that can be.
    fn take_back(&mut self) {
        for state in self.states.iter_mut().filter(|state| state.is_changed) {
            self.windows.take_back(state.id);
            state.is_changed = false;
        }
    }

    /// Have the marks and changes stand, before what can't be taken back.
    fn commit(&mut self) -> Done<W> {
        for state in self.states.iter_mut().filter(|state| state.is_mark_new) {
            if let Some(mark) = state.mark.as_ref().filter(|_| self.windows.text(state.id).is_ok())
            {
                self.windows.set_mark(state.id, mark.clone())?;
            }
            state.is_mark_new = false;
        }
        for state in self.states.iter_mut().filter(|state| state.is_changed) {
            self.windows.finish(state.id);
            state.is_changed = false;
        }
        Ok(())
    }

    /// Take dot and the mark from a window whose text was changed there.
    fn look_again(&mut self, at: usize) -> Done<W> {
        let state = &mut self.states[at];
        (state.dot, state.is_dot_new) = (self.windows.dot(state.id)?, true);
        (state.mark, state.own) = (self.windows.mark(state.id), 0..0);
        Ok(())
    }

    fn finish(&mut self, here: Option<usize>) -> Done<W> {
        self.commit()?;
        for (at, state) in self.states.iter().enumerate().filter(|(_, state)| state.is_dot_new) {
            if self.windows.text(state.id).is_ok() {
                self.windows.select(state.id, state.dot.clone(), here == Some(at))?;
            }
        }
        Ok(())
    }

    fn spend(&mut self, work: u64) -> Result<(), Error> {
        let left = self.work.checked_sub(work).ok_or(regexp::Error::TooSlow)?;
        self.work = left;
        Ok(())
    }

    /// Take the work of reading or writing files, before that is done.
    fn spend_files(&mut self, files: usize) -> Result<(), Error> {
        self.spend(files as u64 * FILE).map_err(|_| Error::TooManyFiles)
    }

    fn spend_bytes(&mut self, len: usize) -> Result<(), Error> {
        self.spend((len as u64 * FILE_BYTE).min(WORK / 2)).map_err(|_| Error::TooManyFiles)
    }

    /// The file `name`, which the command at hand reads.
    fn fetch(&mut self, id: W::Id, name: Range<usize>) -> Result<Fetched<W::Id>, W::Error> {
        let node = self.node;
        self.fetched.retain(|fetched| fetched.id == id);
        if let Some(at) = self.fetched.iter().position(|fetched| fetched.node == node) {
            return Ok(self.fetched.swap_remove(at));
        }
        self.fetched.try_reserve(1).map_err(|_| Error::NoMemory)?;
        self.spend_files(1)?;
        let bytes = self.windows.read(id, &self.source[name])?;
        self.spend_bytes(bytes.len())?;
        Ok(Fetched { id, node, bytes })
    }

    /// What an address stands for, or dot.
    fn range(&mut self, at: usize, place: Option<&Place>) -> Result<Range<usize>, W::Error> {
        let state = &self.states[at];
        let Some(place) = place else { return Ok(state.dot.clone()) };
        let source = &self.source[place.source.clone()];
        let address = Address::parse(source).ok_or(Error::NoAddress)?;
        let mut none = Patterns::default();
        let patterns = match place.seek.map(|seek| &mut self.seeks[seek]) {
            Some(Seek { patterns, first, work }) => {
                self.work =
                    self.work.checked_sub(*work).ok_or(Error::from(regexp::Error::TooSlow))?;
                if let Some(first) = first {
                    patterns.set_last(first).map_err(Error::from)?;
                }
                patterns
            }
            None => &mut none,
        };
        let text = self.windows.text(state.id)?;
        let (dot, mark) = (state.dot.clone(), state.mark.clone());
        let found = text.find_address_within(&address, dot, mark, patterns, &mut self.work);
        Ok(found.map_err(Error::from)?)
    }

    /// Have dot be `range` with what the last changes from the number `first` on put there.
    fn set_dot(&mut self, at: usize, range: Range<usize>, first: usize) {
        let state = &mut self.states[at];
        state.own = first..state.batch.len();
        state.dot = range;
        state.is_dot_new = true;
    }

    /// Do a command on the window of the state `here`, and return that of the window that the
    /// next one is for.
    fn exec(&mut self, node: usize, here: Option<usize>) -> Result<Option<usize>, W::Error> {
        self.node = node;
        self.spend(STEP)?;
        let nodes = self.nodes;
        let Node { address, kind, end, .. } = &nodes[node];
        match kind {
            Kind::Windows { regexp, is_not } => {
                self.in_windows(node, regexp.map(|regexp| &self.regexps[regexp]), *is_not, here)?;
                return Ok(here);
            }
            Kind::Menu => {
                self.menu(here)?;
                return Ok(here);
            }
            Kind::File { command, names } => return self.file(*command, names.clone(), here),
            _ => (),
        }
        let at = here.ok_or(Error::NoWindow)?;
        let id = self.states[at].id;
        if let Kind::Undo(n) = kind {
            self.check_unchanged()?;
            self.commit()?;
            self.windows.undo(id, *n)?;
            self.look_again(at)?;
            return Ok(here);
        }
        let range = match (kind, address) {
            (Kind::Write { .. }, None) => 0..self.windows.text(id)?.len(),
            _ => self.range(at, address.as_ref())?,
        };
        let first = self.states[at].batch.len();
        match kind {
            Kind::Select => self.set_dot(at, range, first),
            Kind::Insert { side, text } => {
                let range = match side {
                    Side::Before => range.start..range.start,
                    Side::After => range.end..range.end,
                    Side::Instead => range,
                };
                self.change(at, range.clone(), &self.texts[text.clone()])?;
                self.set_dot(at, range, first);
            }
            Kind::Delete => {
                self.change(at, range.clone(), b"")?;
                self.set_dot(at, range, first);
            }
            Kind::Substitute { regexp, text, nth, is_all } => {
                let text = &self.texts[text.clone()];
                self.substitute(at, &range, &self.regexps[*regexp], text, *nth, *is_all)?;
                self.set_dot(at, range, first);
            }
            Kind::Copy { to, is_move } => self.copy(at, range, to, *is_move)?,
            Kind::Print => {
                let text = self.windows.text(id)?;
                for piece in text.slices(range.clone()) {
                    print(self.out, piece)?;
                }
                self.set_dot(at, range, first);
            }
            Kind::Where { is_characters } => self.print_place(id, range, *is_characters)?,
            Kind::Mark => {
                let state = &mut self.states[at];
                (state.mark, state.is_mark_new) = (Some(range), true);
            }
            Kind::Read { name } => {
                let fetched = self.fetch(id, name.clone())?;
                self.change(at, range.clone(), &fetched.bytes)?;
                self.fetched.push(fetched);
                self.set_dot(at, range, first);
            }
            Kind::Write { name } => {
                self.check_unchanged()?;
                self.spend_files(1)?;
                self.spend_bytes(range.len())?;
                self.fetched.clear();
                self.commit()?;
                self.windows.write(id, &self.source[name.clone()], range)?;
            }
            Kind::Block => {
                self.set_dot(at, range.clone(), first);
                let mut inner = node + 1;
                while inner < *end {
                    self.exec_at(inner, at, range.clone())?;
                    inner = self.nodes[inner].end;
                }
            }
            Kind::If { regexp, is_not } => {
                let text = self.windows.text(id)?;
                let text = text.bytes(0..text.len());
                let found = self.regexps[*regexp].find_in(text, range.clone(), &mut self.work);
                if found.map_err(Error::from)?.is_some() != *is_not {
                    self.exec_at(node + 1, at, range)?;
                }
            }
            Kind::Each { regexp, is_between } => {
                let regexp = &self.regexps[*regexp];
                let mut last = None;
                let mut before = range.start;
                while let Some(found) = self.next(at, regexp, &range, &mut last)? {
                    let part = if *is_between { before..found.start() } else { found.range() };
                    before = found.end();
                    self.exec_at(node + 1, at, part)?;
                }
                if *is_between {
                    self.exec_at(node + 1, at, before..range.end)?;
                }
            }
            Kind::Shell { .. } => return Err(Error::NotAlone.into()),
            Kind::Windows { .. } | Kind::Menu | Kind::File { .. } | Kind::Undo(_) => (),
        }
        Ok(here)
    }

    /// Do a command with `dot` for dot.
    fn exec_at(&mut self, node: usize, at: usize, dot: Range<usize>) -> Done<W> {
        let first = self.states[at].batch.len();
        self.set_dot(at, dot, first);
        self.exec(node, Some(at)).map(drop)
    }

    /// The match in `range` after the one that ended at `last`.  An empty one right there is
    /// passed over.
    fn next(
        &mut self,
        at: usize,
        regexp: &Regexp,
        range: &Range<usize>,
        last: &mut Option<usize>,
    ) -> Result<Option<Match>, W::Error> {
        self.spend(STEP)?;
        let text = self.windows.text(self.states[at].id)?;
        let from = last.unwrap_or(range.start);
        let after = text.next(from);
        let bytes = text.bytes(0..text.len());
        let mut find =
            |from| regexp.find_in(bytes, from..range.end, &mut self.work).map_err(Error::from);
        let mut found = find(from)?;
        if last.is_some() && found.is_some_and(|found| found.range() == (from..from)) {
            found = if from < range.end { find(after)? } else { None };
        }
        *last = found.map(|found| found.end());
        Ok(found)
    }

    fn change(&mut self, at: usize, range: Range<usize>, new: &[u8]) -> Result<(), Error> {
        let state = &mut self.states[at];
        if state.batch.new_len() + new.len() > state.limit {
            return Err(Error::TooLarge);
        }
        Ok(state.batch.add(range, [new, b""])?)
    }

    fn substitute(
        &mut self,
        at: usize,
        range: &Range<usize>,
        regexp: &Regexp,
        new: &[u8],
        nth: usize,
        is_all: bool,
    ) -> Done<W> {
        let mut last = None;
        let mut number = 0;
        while let Some(found) = self.next(at, regexp, range, &mut last)? {
            number += 1;
            if number < nth {
                continue;
            }
            let State { id, batch, limit, .. } = &mut self.states[at];
            let text = self.windows.text(*id)?;
            let text = text.bytes(0..text.len());
            batch.add_with(found.range(), |out| {
                substitute(new, &found, text, out).map_err(Error::from)
            })?;
            if batch.new_len() > *limit {
                return Err(Error::TooLarge.into());
            }
            if !is_all {
                break;
            }
        }
        Ok(())
    }

    /// Copy or move `range` to after the address `to`.
    fn copy(&mut self, at: usize, range: Range<usize>, to: &Place, is_move: bool) -> Done<W> {
        let to = self.range(at, Some(to))?.end;
        if is_move && range.start < to && to < range.end {
            return Err(Error::NotInOrder.into());
        }
        let is_before = is_move && to <= range.start;
        if is_move && !is_before {
            self.change(at, range.clone(), b"")?;
        }
        let State { id, batch, limit, .. } = &mut self.states[at];
        if batch.new_len() + range.len() > *limit {
            return Err(Error::TooLarge.into());
        }
        let first = batch.len();
        batch.add(to..to, self.windows.text(*id)?.slices(range.clone())).map_err(Error::from)?;
        self.set_dot(at, to..to, first);
        if is_before {
            self.change(at, range, b"")?;
        }
        Ok(())
    }

    /// Print which lines or characters `range` is.
    fn print_place(&mut self, id: W::Id, range: Range<usize>, is_characters: bool) -> Done<W> {
        let before = self.out.len();
        self.windows.name(id, self.out)?;
        if self.out.len() > before {
            print(self.out, b":")?;
        }
        let text = self.windows.text(id)?;
        self.work = self
            .work
            .checked_sub(COUNT + text.len() as u64 / PER_BYTES)
            .ok_or(Error::from(regexp::Error::TooSlow))?;
        let Range { start, end } = range;
        let (mark, [first, last]) = if is_characters {
            (&b"#"[..], [start, end].map(|at| text.chars_before(at)))
        } else {
            let last = if start < end { text.previous(end) } else { end };
            (&b""[..], [start, last].map(|at| text.line_at(at)))
        };
        print(self.out, mark)?;
        print_number(self.out, first)?;
        if last != first {
            print(self.out, b",")?;
            print(self.out, mark)?;
            print_number(self.out, last)?;
        }
        Ok(print(self.out, b"\n")?)
    }

    /// Add the line of a window in the menu.
    fn entry(&mut self, id: W::Id, here: Option<usize>, out: &mut Vec<u8>) -> Done<W> {
        let is_here = here.is_some_and(|here| self.states[here].id == id);
        let unsaved = if self.windows.is_unsaved(id) { b'\'' } else { b' ' };
        print(out, &[unsaved, b'+', if is_here { b'.' } else { b' ' }, b' '])?;
        self.windows.name(id, out)
    }

    fn list(&mut self) -> Result<Vec<W::Id>, Error> {
        let mut ids = Vec::new();
        self.windows.list(&mut |id| {
            ids.try_reserve(1).map_err(|_| Error::NoMemory)?;
            ids.push(id);
            Ok(())
        })?;
        Ok(ids)
    }

    fn menu(&mut self, here: Option<usize>) -> Done<W> {
        for id in self.list()? {
            self.print_entry(id, here)?;
        }
        Ok(())
    }

    fn print_entry(&mut self, id: W::Id, here: Option<usize>) -> Done<W> {
        let mut line = Vec::new();
        self.entry(id, here, &mut line)?;
        print(&mut line, b"\n")?;
        Ok(print(self.out, &line)?)
    }

    /// Do the command after `node` in each window whose line in the menu has a match, or none.
    fn in_windows(
        &mut self,
        node: usize,
        regexp: Option<&Regexp>,
        is_not: bool,
        here: Option<usize>,
    ) -> Done<W> {
        let mut line = Vec::new();
        for id in self.list()? {
            if self.windows.text(id).is_err() {
                continue;
            }
            line.clear();
            self.entry(id, here, &mut line)?;
            let found = regexp.map(|regexp| regexp.find_within(&line, 0, &mut self.work));
            let found = found.transpose().map_err(Error::from)?;
            if found.is_none_or(|found| found.is_some() != is_not) {
                let state = self.enter(id)?;
                self.exec(node + 1, Some(state))?;
            }
        }
        Ok(())
    }

    /// Expect no changes that aren't made yet.
    fn check_unchanged(&self) -> Result<(), Error> {
        let is_changed = self.states.iter().any(|state| !state.batch.is_empty());
        if is_changed { Err(Error::AfterChange) } else { Ok(()) }
    }

    /// Do a command about files.
    fn file(
        &mut self,
        command: FileCommand,
        names: Range<usize>,
        here: Option<usize>,
    ) -> Result<Option<usize>, W::Error> {
        let id = here.map(|here| self.states[here].id);
        let names = &self.source[names];
        let is_said = command == FileCommand::Name;
        if is_said && names.is_empty() {
            id.map_or(Ok(()), |id| self.print_entry(id, here))?;
            return Ok(here);
        }
        self.check_unchanged()?;
        let is_read = matches!(command, FileCommand::Load | FileCommand::Open);
        if is_read {
            let count =
                names.split(u8::is_ascii_whitespace).filter(|name| !name.is_empty()).count();
            self.spend_files(count.max(1))?;
        }
        self.commit()?;
        let id = self.windows.file(id, command, names)?;
        let here = id.map(|id| self.enter(id)).transpose()?;
        if let Some(id) = id {
            if is_said {
                self.print_entry(id, here)?;
            }
            if is_read {
                let len = self.windows.text(id)?.len();
                self.spend_bytes(len)?;
            }
        }
        if command == FileCommand::Load
            && let Some(here) = here
        {
            self.look_again(here)?;
            self.set_dot(here, 0..0, 0);
        }
        Ok(here)
    }
}

fn print(out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), Error> {
    if out.len() + bytes.len() > MAX_OUTPUT {
        return Err(Error::TooMuchOutput);
    }
    out.try_reserve(bytes.len()).map_err(|_| Error::NoMemory)?;
    out.extend_from_slice(bytes);
    Ok(())
}

fn print_number(out: &mut Vec<u8>, number: usize) -> Result<(), Error> {
    let mut digits = [0; 20];
    let mut at = digits.len();
    let mut rest = number;
    loop {
        at -= 1;
        digits[at] = b'0' + (rest % 10) as u8;
        rest /= 10;
        if rest == 0 {
            return print(out, &digits[at..]);
        }
    }
}
