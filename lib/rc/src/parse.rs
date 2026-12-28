//! Reading commands.

use alloc::{borrow::ToOwned, boxed::Box, format, rc::Rc, string::String, vec, vec::Vec};

use crate::{
    AndOr, Assignment, Case, Command, Connective, End, Error, HereDocument, Item, List, Literal,
    MAX_DEPTH, Mode, Pipe, Pipeline, Redirection, Scoped, Simple, Word,
    scan::{self, Result, Scanner, Stop},
};

/// What [`parse`] makes of the input so far.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Parsed {
    /// The first line of commands, with the lines it goes on over and its here
    /// documents, and the length of all that.  A blank line is an empty list.
    Complete(List, usize),
    /// The input ends before the commands do.
    NeedMore,
    /// The line of the error is counted from the start of the input.
    Error(Error),
}

/// Read the first line of commands of `input`.  With `is_last` there is no more input
/// than this: its last line may lack a newline, and the answer is never
/// [`Parsed::NeedMore`].
///
/// Each call starts from the start of `input`, so asking again for each line of a long
/// function or here document takes time by the square of its length.  A caller reads all
/// the input there is before it asks, and only a terminal's comes a line at a time.
pub fn parse(input: &[u8], is_last: bool) -> Parsed {
    let mut parser = Parser::new(input, is_last, Vec::new());
    let mut result = parser.list(Close::Line);
    let bodies = core::mem::take(&mut parser.scanner.bodies);
    if result.is_ok() && !bodies.is_empty() {
        parser = Parser::new(input, is_last, bodies);
        result = parser.list(Close::Line);
    }
    match result {
        Ok(list) => Parsed::Complete(list, parser.scanner.consumed()),
        Err(Stop::NeedMore) => Parsed::NeedMore,
        Err(Stop::Error(error)) => Parsed::Error(error),
    }
}

/// What ends a list.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Close {
    Line,
    Brace,
    Parenthesis,
}

/// A body comes after the rest of its line, so input with here documents is parsed
/// twice: the first time finds the bodies, and the second puts them in the tree.
struct Parser<'a> {
    scanner: Scanner<'a>,
    /// The bodies in the order of their markers, when they are known.
    bodies: vec::IntoIter<&'a [u8]>,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(input: &'a [u8], is_last: bool, bodies: Vec<&'a [u8]>) -> Parser<'a> {
        Parser { scanner: Scanner::new(input, is_last), bodies: bodies.into_iter(), depth: 0 }
    }

    /// Do `read` one level further down.
    fn nested<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth == MAX_DEPTH {
            return Err(self.scanner.error("nested too deeply"));
        }
        self.depth += 1;
        let result = read(self);
        self.depth -= 1;
        result
    }

    /// The error of what is next having no place here.
    fn unexpected(&self) -> Result<Stop> {
        let byte = self.scanner.peek()?;
        let what = match byte {
            b'\n' => String::from("newline"),
            _ if scan::is_word_byte(byte) => String::from("word"),
            _ => String::from(char::from(byte)),
        };
        Ok(self.scanner.error(format!("unexpected {what}")))
    }

    fn expect(&mut self, byte: u8) -> Result<()> {
        if self.scanner.skip(byte)? { Ok(()) } else { Err(self.unexpected()?) }
    }

    /// Read commands through what closes them.
    fn list(&mut self, close: Close) -> Result<List> {
        let mut items = Vec::new();
        while !self.is_closed(close)? {
            items.push(self.item(close)?);
        }
        Ok(List { items })
    }

    /// Skip what separates commands, and what closes the list if that is next.
    fn is_closed(&mut self, close: Close) -> Result<bool> {
        loop {
            self.scanner.skip_blanks()?;
            match self.scanner.peek()? {
                b';' => self.scanner.at += 1,
                b'\n' => {
                    self.scanner.newline()?;
                    if close == Close::Line {
                        return Ok(true);
                    }
                }
                b'}' if close == Close::Brace => break,
                b')' if close == Close::Parenthesis => break,
                _ => return Ok(false),
            }
        }
        self.scanner.at += 1;
        Ok(true)
    }

    /// Read a command and the `&` after it, and see that it ends there.
    fn item(&mut self, close: Close) -> Result<Item> {
        let command = self.and_or()?;
        self.scanner.skip_blanks()?;
        let is_background = self.scanner.skip(b'&')?;
        if !is_background {
            self.expect_end(close)?;
        }
        Ok(Item { command, is_background })
    }

    fn expect_end(&mut self, close: Close) -> Result<()> {
        self.scanner.skip_blanks()?;
        match (self.scanner.peek()?, close) {
            (b';' | b'\n', _) | (b'}', Close::Brace) | (b')', Close::Parenthesis) => Ok(()),
            _ => Err(self.unexpected()?),
        }
    }

    fn and_or(&mut self) -> Result<Command> {
        let first = self.pipeline()?;
        let mut rest = Vec::new();
        loop {
            self.scanner.skip_blanks()?;
            let connective = match self.scanner.peek()? {
                b'&' if self.scanner.peek_at(1)? == b'&' => Connective::And,
                b'|' => Connective::Or,
                _ => break,
            };
            self.scanner.at += 2;
            self.scanner.skip_lines()?;
            rest.push((connective, self.pipeline()?));
        }
        if rest.is_empty() {
            return Ok(first);
        }
        Ok(Command::AndOr(AndOr { first: Box::new(first), rest }))
    }

    fn pipeline(&mut self) -> Result<Command> {
        let first = self.nested(Self::command)?;
        let mut rest = Vec::new();
        loop {
            self.scanner.skip_blanks()?;
            if self.scanner.peek()? != b'|' || self.scanner.peek_at(1)? == b'|' {
                break;
            }
            self.scanner.at += 1;
            let pipe = self.pipe()?;
            self.scanner.skip_lines()?;
            rest.push((pipe, self.nested(Self::command)?));
        }
        if rest.is_empty() {
            return Ok(first);
        }
        Ok(Command::Pipeline(Pipeline { first: Box::new(first), rest }))
    }

    /// Read the descriptors after a `|`.
    fn pipe(&mut self) -> Result<Pipe> {
        match self.brackets()? {
            None => Ok(Pipe { output: 1, input: 0 }),
            Some((output, None)) => Ok(Pipe { output, input: 0 }),
            Some((input, Some(Some(output)))) => Ok(Pipe { output, input }),
            Some((_, Some(None))) => Err(self.scanner.error("bad descriptor")),
        }
    }

    /// Read `[a]`, `[a=b]` or `[a=]`, if there is one.
    fn brackets(&mut self) -> Result<Option<(u32, Option<Option<u32>>)>> {
        if !self.scanner.skip(b'[')? {
            return Ok(None);
        }
        let first = self.scanner.descriptor()?;
        let second = if !self.scanner.skip(b'=')? {
            None
        } else if self.scanner.peek()? == b']' {
            Some(None)
        } else {
            Some(Some(self.scanner.descriptor()?))
        };
        if !self.scanner.skip(b']')? {
            return Err(self.scanner.error("bad descriptor"));
        }
        Ok(Some((first, second)))
    }

    /// Read a command that is no pipeline, unless `!`, `@` or a body makes it hold one.
    fn command(&mut self) -> Result<Command> {
        let mut assignments = Vec::new();
        let mut redirections = Vec::new();
        let command = loop {
            self.scanner.skip_blanks()?;
            if self.is_at_redirection()? {
                redirections.push(self.redirection()?);
                continue;
            }
            if let Some(keyword) = self.scanner.keyword()? {
                self.scanner.at += keyword.len();
                break self.compound(keyword, &mut redirections)?;
            }
            if self.scanner.peek()? == b'{' {
                self.scanner.at += 1;
                let block = Command::Block(self.list(Close::Brace)?);
                self.redirections(&mut redirections)?;
                break block;
            }
            let mut words = Vec::new();
            if self.is_at_argument()? {
                let word = self.argument()?;
                if self.scanner.skip(b'=')? {
                    let name = self.literal_name(word)?;
                    if !self.is_at_argument()? {
                        return Err(self.scanner.error("missing value after ="));
                    }
                    assignments.push(Assignment { name, value: self.argument()? });
                    continue;
                }
                words.push(word);
                self.arguments(&mut words, &mut redirections)?;
            } else if assignments.is_empty() && redirections.is_empty() {
                return Err(self.unexpected()?);
            }
            return Ok(Command::Simple(Simple { assignments, words, redirections }));
        };
        if assignments.is_empty() && redirections.is_empty() {
            return Ok(command);
        }
        Ok(Command::Scoped(Scoped { assignments, redirections, command: Box::new(command) }))
    }

    /// Read the rest of the command that `keyword` starts.
    fn compound(&mut self, keyword: &[u8], outer: &mut Vec<Redirection>) -> Result<Command> {
        self.scanner.skip_blanks()?;
        match keyword {
            b"!" => Ok(Command::Not(Box::new(self.pipeline()?))),
            b"@" => Ok(Command::Subshell(Box::new(self.pipeline()?))),
            b"~" => {
                if !self.is_at_argument()? {
                    return Err(self.scanner.error("missing subject after ~"));
                }
                let subject = self.argument()?;
                let mut patterns = Vec::new();
                self.arguments(&mut patterns, outer)?;
                Ok(Command::Match { subject, patterns })
            }
            b"if" if self.scanner.keyword()? == Some(b"not") => {
                self.scanner.at += b"not".len();
                Ok(Command::IfNot(self.body()?))
            }
            b"if" => {
                let condition = self.condition()?;
                Ok(Command::If { condition, body: self.body()? })
            }
            b"while" => {
                let condition = self.condition()?;
                Ok(Command::While { condition, body: self.body()? })
            }
            b"for" => self.for_loop(),
            b"switch" => self.switch(),
            b"fn" => {
                let mut names = Vec::from([self.name()?]);
                self.scanner.skip_blanks()?;
                while self.is_at_argument()? {
                    names.push(self.name()?);
                    self.scanner.skip_blanks()?;
                }
                if !self.scanner.skip(b'{')? {
                    return Ok(Command::RemoveFunction { names });
                }
                Ok(Command::Function { names, body: Rc::new(self.list(Close::Brace)?) })
            }
            _ => {
                let keyword = String::from_utf8_lossy(keyword);
                Err(self.scanner.error(format!("unexpected {keyword}")))
            }
        }
    }

    /// Read a command that may start on a later line, and takes all it can.
    fn body(&mut self) -> Result<Box<Command>> {
        self.scanner.skip_lines()?;
        Ok(Box::new(self.and_or()?))
    }

    fn condition(&mut self) -> Result<List> {
        self.expect(b'(')?;
        self.list(Close::Parenthesis)
    }

    fn for_loop(&mut self) -> Result<Command> {
        self.expect(b'(')?;
        self.scanner.skip_lines()?;
        let name = self.name()?;
        self.scanner.skip_blanks()?;
        let mut words = None;
        if self.scanner.keyword()? == Some(b"in") {
            self.scanner.at += b"in".len();
            words = Some(self.lines_of_words()?);
        }
        self.expect(b')')?;
        Ok(Command::For { name, words, body: self.body()? })
    }

    fn switch(&mut self) -> Result<Command> {
        self.expect(b'(')?;
        self.scanner.skip_lines()?;
        if !self.is_at_argument()? {
            return Err(self.unexpected()?);
        }
        let subject = self.argument()?;
        self.scanner.skip_blanks()?;
        self.expect(b')')?;
        self.scanner.skip_lines()?;
        self.expect(b'{')?;
        let mut cases: Vec<Case> = Vec::new();
        while !self.is_closed(Close::Brace)? {
            if self.is_at_case()? {
                self.scanner.at += b"case".len();
                let patterns = self.words()?;
                self.expect_end(Close::Brace)?;
                cases.push(Case { patterns, body: List::default() });
                continue;
            }
            let item = self.item(Close::Brace)?;
            if let Some(case) = cases.last_mut() {
                case.body.items.push(item);
            }
        }
        Ok(Command::Switch { subject, cases })
    }

    fn is_at_case(&mut self) -> Result<bool> {
        let start = self.scanner.at;
        let word = self.scanner.unquoted()?;
        let is_whole = !matches!(self.scanner.peek()?, b'^' | b'$' | b'\'' | b'`' | b'=');
        self.scanner.at = start;
        Ok(word == b"case" && is_whole)
    }

    /// Read the name of a variable or a function.
    fn name(&mut self) -> Result<Vec<u8>> {
        self.scanner.skip_blanks()?;
        if !self.is_at_argument()? {
            return Err(self.scanner.error("missing name"));
        }
        let word = self.argument()?;
        self.literal_name(word)
    }

    fn literal_name(&self, word: Word) -> Result<Vec<u8>> {
        match word {
            Word::Literal(name) if !name.bytes().is_empty() => Ok(name.bytes().to_owned()),
            _ => Err(self.scanner.error("bad name")),
        }
    }

    fn is_at_pipe_name(&self) -> Result<bool> {
        Ok(matches!(self.scanner.peek()?, b'<' | b'>') && self.scanner.peek_at(1)? == b'{')
    }

    fn is_at_redirection(&self) -> Result<bool> {
        Ok(matches!(self.scanner.peek()?, b'<' | b'>') && !self.is_at_pipe_name()?)
    }

    fn is_at_argument(&self) -> Result<bool> {
        Ok(matches!(self.scanner.peek()?, b'$' | b'\'' | b'`' | b'(')
            || self.scanner.is_at_word()?
            || self.is_at_pipe_name()?)
    }

    fn redirection(&mut self) -> Result<Redirection> {
        let is_input = self.scanner.peek()? == b'<';
        self.scanner.at += 1;
        let mode = match (is_input, self.scanner.peek()?) {
            (true, b'<') => {
                self.scanner.at += 1;
                return self.here_document();
            }
            (true, b'>') => Mode::ReadWrite,
            (false, b'>') => Mode::Append,
            (true, _) => Mode::Read,
            (false, _) => Mode::Write,
        };
        self.scanner.at += usize::from(matches!(mode, Mode::ReadWrite | Mode::Append));
        let descriptor = match (self.brackets()?, mode) {
            (None, _) => mode.descriptor(),
            (Some((descriptor, None)), _) => descriptor,
            (Some((descriptor, Some(Some(of)))), Mode::Read | Mode::Write | Mode::ReadWrite) => {
                return Ok(Redirection::Copy { descriptor, of });
            }
            (Some((descriptor, Some(None))), Mode::Read | Mode::Write) => {
                return Ok(Redirection::Close { descriptor });
            }
            _ => return Err(self.scanner.error("bad descriptor")),
        };
        self.scanner.skip_blanks()?;
        if !self.is_at_argument()? {
            return Err(self.scanner.error("missing file name"));
        }
        Ok(Redirection::File { mode, descriptor, file: self.argument()? })
    }

    fn here_document(&mut self) -> Result<Redirection> {
        let descriptor = match self.brackets()? {
            None => 0,
            Some((descriptor, None)) => descriptor,
            Some(_) => return Err(self.scanner.error("bad descriptor")),
        };
        self.scanner.skip_blanks()?;
        let marker = if self.is_at_argument()? { Some(self.argument()?) } else { None };
        let marker = match marker {
            Some(Word::Literal(marker)) if !marker.bytes().contains(&b'\n') => marker,
            _ => return Err(self.scanner.error("bad here document marker")),
        };
        let is_quoted = marker.is_quoted();
        let marker = marker.bytes().to_owned();
        self.scanner.expect_body(marker.clone());
        let body = self.bodies.next().unwrap_or_default().to_owned();
        let document = HereDocument { marker, is_quoted, body };
        Ok(Redirection::Here { descriptor, document })
    }

    /// Read arguments and redirections, as many as there are.
    fn arguments(
        &mut self,
        words: &mut Vec<Word>,
        redirections: &mut Vec<Redirection>,
    ) -> Result<()> {
        loop {
            words.append(&mut self.words()?);
            if !self.is_at_redirection()? {
                return Ok(());
            }
            redirections.push(self.redirection()?);
        }
    }

    /// Read redirections, as many as there are.
    fn redirections(&mut self, redirections: &mut Vec<Redirection>) -> Result<()> {
        loop {
            self.scanner.skip_blanks()?;
            if !self.is_at_redirection()? {
                return Ok(());
            }
            redirections.push(self.redirection()?);
        }
    }

    /// Read arguments, as many as there are.
    fn words(&mut self) -> Result<Vec<Word>> {
        let mut words = Vec::new();
        loop {
            self.scanner.skip_blanks()?;
            if !self.is_at_argument()? {
                return Ok(words);
            }
            words.push(self.argument()?);
        }
    }

    /// Read words with `^` between them, or where one is free: before anything but a `(`
    /// that no white space comes before.
    fn argument(&mut self) -> Result<Word> {
        let mut parts = vec![self.nested(Self::part)?];
        while self.skip_caret()? || self.scanner.peek()? != b'(' && self.is_at_argument()? {
            parts.push(self.nested(Self::part)?);
        }
        match parts.pop() {
            Some(only) if parts.is_empty() => Ok(only),
            last => {
                parts.extend(last);
                Ok(Word::Concatenation(parts))
            }
        }
    }

    /// Skip a `^` and the blanks around it, or nothing.
    fn skip_caret(&mut self) -> Result<bool> {
        let start = (self.scanner.at, self.scanner.line);
        self.scanner.skip_blanks()?;
        if self.scanner.skip(b'^')? {
            self.scanner.skip_blanks()?;
            return Ok(true);
        }
        (self.scanner.at, self.scanner.line) = start;
        Ok(false)
    }

    /// Read a word between carets.
    fn part(&mut self) -> Result<Word> {
        let byte = self.scanner.peek()?;
        match byte {
            b'\'' => Ok(Word::Literal(Literal::quoted(self.scanner.quoted()?))),
            b'$' => self.variable(),
            b'`' => {
                self.scanner.at += 1;
                self.expect(b'{')?;
                Ok(Word::Backquote(self.list(Close::Brace)?))
            }
            b'(' => {
                self.scanner.at += 1;
                let words = self.lines_of_words()?;
                self.expect(b')')?;
                Ok(Word::List(words))
            }
            b'<' | b'>' if self.is_at_pipe_name()? => {
                self.scanner.at += 2;
                let end = if byte == b'<' { End::Output } else { End::Input };
                Ok(Word::PipeName(end, self.list(Close::Brace)?))
            }
            _ => {
                let Some(word) = Literal::unquoted(self.scanner.unquoted()?) else {
                    return Err(self.unexpected()?);
                };
                Ok(Word::Literal(word))
            }
        }
    }

    /// Read the words in parentheses, which may be on several lines.
    fn lines_of_words(&mut self) -> Result<Vec<Word>> {
        let mut words = Vec::new();
        loop {
            self.scanner.skip_lines()?;
            if !self.is_at_argument()? {
                return Ok(words);
            }
            words.push(self.argument()?);
        }
    }

    /// Read a `$` and what goes with it.
    fn variable(&mut self) -> Result<Word> {
        self.scanner.at += 1;
        let operator = self.scanner.peek()?;
        self.scanner.at += usize::from(matches!(operator, b'#' | b'"'));
        let name = match self.scanner.peek()? {
            b'$' | b'\'' | b'(' | b'`' => self.nested(Self::part)?,
            _ => match Literal::unquoted(self.scanner.name()?) {
                Some(name) => Word::Literal(name),
                None => return Err(self.scanner.error("missing variable name")),
            },
        };
        let name = Box::new(name);
        match operator {
            b'#' => Ok(Word::Count(name)),
            b'"' => Ok(Word::Joined(name)),
            _ if self.scanner.skip(b'(')? => {
                let subscripts = Some(self.words()?);
                self.expect(b')')?;
                Ok(Word::Variable { name, subscripts })
            }
            _ => Ok(Word::Variable { name, subscripts: None }),
        }
    }
}
