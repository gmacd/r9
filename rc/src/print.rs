//! Writing a tree as text that is read back as an equal one.
//!
//! A tree that the parser never makes, such as a pipeline in a pipeline, is written
//! with braces or parentheses that keep its meaning.  A command called by an unquoted
//! `case` has its redirections first, as in a `switch` nothing else lets it be one.

use alloc::vec::Vec;

use crate::{
    Command, Connective, End, HereDocument, Item, List, Literal, Mode, Pipe, Redirection, Word,
    scan,
};

/// The text of a line of commands, through its newline and its here documents.
pub fn print(list: &List) -> Vec<u8> {
    let mut printer = Printer::default();
    printer.list(list);
    printer.finish()
}

/// The text that defines the function `name`, which is also its value in the
/// environment.  It is one line of commands to the parser.
pub fn print_function(name: &[u8], body: &List) -> Vec<u8> {
    let mut printer = Printer::default();
    printer.function([name], body);
    printer.finish()
}

/// The text that assigns `values` to the variable `name`.
pub fn print_assignment(name: &[u8], values: &[Vec<u8>]) -> Vec<u8> {
    let mut printer = Printer::default();
    printer.name(name);
    printer.put(b"=");
    match values {
        [value] => printer.string(value),
        _ => {
            printer.put(b"(");
            for (index, value) in values.iter().enumerate() {
                printer.put(if index > 0 { b" " } else { b"" });
                printer.string(value);
            }
            printer.put(b")");
        }
    }
    printer.finish()
}

/// The text of a simple command with the words `words`, which stand for themselves.
pub fn print_words(words: &[Vec<u8>]) -> Vec<u8> {
    let mut printer = Printer::default();
    for (index, word) in words.iter().enumerate() {
        if index == 0 {
            printer.name(word);
        } else {
            printer.put(b" ");
            printer.string(word);
        }
    }
    printer.finish()
}

#[derive(Default)]
struct Printer<'a> {
    out: Vec<u8>,
    depth: usize,
    /// The here documents to write after the next newline.
    documents: Vec<&'a HereDocument>,
}

impl<'a> Printer<'a> {
    fn finish(mut self) -> Vec<u8> {
        self.newline();
        self.out
    }

    fn put(&mut self, text: &[u8]) {
        self.out.extend_from_slice(text);
    }

    fn put_number(&mut self, number: u32) {
        self.put(alloc::format!("{number}").as_bytes());
    }

    /// End the line.  A `\` that ends it is kept from joining the next.
    fn newline(&mut self) {
        if self.out.ends_with(b"\\") {
            self.put(b" ");
        }
        self.put(b"\n");
        for document in core::mem::take(&mut self.documents) {
            self.put(&document.body);
            self.put(&document.marker);
            self.put(b"\n");
        }
    }

    fn start_line(&mut self) {
        self.newline();
        self.out.resize(self.out.len() + self.depth, b'\t');
    }

    fn list(&mut self, list: &'a List) {
        for (index, item) in list.items.iter().enumerate() {
            if index > 0 {
                self.put(if list.items[index - 1].is_background { b" " } else { b"; " });
            }
            self.item(item);
        }
    }

    fn item(&mut self, item: &'a Item) {
        self.command(&item.command);
        self.put(if item.is_background { b" &" } else { b"" });
    }

    /// Write commands in braces, each on a line of its own.
    fn block(&mut self, list: &'a List) {
        self.put(b"{");
        self.depth += 1;
        for item in &list.items {
            self.start_line();
            self.item(item);
        }
        self.depth -= 1;
        self.start_line();
        self.put(b"}");
    }

    fn function<'n>(&mut self, names: impl IntoIterator<Item = &'n [u8]>, body: &'a List) {
        self.functions(names);
        self.put(b" ");
        self.block(body);
    }

    fn functions<'n>(&mut self, names: impl IntoIterator<Item = &'n [u8]>) {
        self.put(b"fn");
        for name in names {
            self.put(b" ");
            self.name(name);
        }
    }

    fn command(&mut self, command: &'a Command) {
        match command {
            Command::Simple(simple) => {
                let mut separator: &[u8] = b"";
                let is_case = matches!(simple.words.first(), Some(Word::Literal(word))
                    if !word.is_quoted() && word.bytes() == b"case");
                let (before, after) = simple.redirections.split_at(if is_case {
                    simple.redirections.len()
                } else {
                    0
                });
                for assignment in &simple.assignments {
                    self.put(separator);
                    self.name(&assignment.name);
                    self.put(b"=");
                    self.word(&assignment.value);
                    separator = b" ";
                }
                for redirection in before {
                    self.put(separator);
                    self.redirection(redirection);
                    separator = b" ";
                }
                if let Some((first, rest)) = simple.words.split_first() {
                    self.put(separator);
                    let start = self.out.len();
                    self.word(first);
                    if scan::is_keyword(&self.out[start..]) {
                        self.out.insert(start, b'\'');
                        self.out.push(b'\'');
                    }
                    self.arguments(rest);
                    separator = b" ";
                }
                for redirection in after {
                    self.put(separator);
                    self.redirection(redirection);
                    separator = b" ";
                }
                if separator.is_empty() {
                    self.put(b"{}");
                }
            }
            Command::Match { subject, patterns } => {
                self.put(b"~ ");
                self.word(subject);
                self.arguments(patterns);
            }
            Command::Block(list) => self.block(list),
            Command::Scoped(scoped) => {
                for assignment in &scoped.assignments {
                    self.name(&assignment.name);
                    self.put(b"=");
                    self.word(&assignment.value);
                    self.put(b" ");
                }
                for redirection in &scoped.redirections {
                    self.redirection(redirection);
                    self.put(b" ");
                }
                let is_plain = matches!(
                    *scoped.command,
                    Command::Simple(_)
                        | Command::Scoped(_)
                        | Command::Pipeline(_)
                        | Command::AndOr(_)
                );
                self.operand(&scoped.command, is_plain);
            }
            Command::Pipeline(pipeline) => {
                let is_joint =
                    |command: &Command| matches!(command, Command::Pipeline(_) | Command::AndOr(_));
                let last = pipeline.rest.len();
                let first = &*pipeline.first;
                self.operand(first, is_joint(first) || last > 0 && takes_pipe(first));
                for (index, (pipe, command)) in pipeline.rest.iter().enumerate() {
                    self.pipe(*pipe);
                    let is_last = index + 1 == last;
                    self.operand(command, is_joint(command) || !is_last && takes_pipe(command));
                }
            }
            Command::AndOr(and_or) => {
                let is_joint = |command: &Command| matches!(command, Command::AndOr(_));
                let last = and_or.rest.len();
                let first = &*and_or.first;
                self.operand(first, is_joint(first) || last > 0 && takes_and_or(first));
                for (index, (connective, command)) in and_or.rest.iter().enumerate() {
                    self.put(match connective {
                        Connective::And => b" && ",
                        Connective::Or => b" || ",
                    });
                    let is_last = index + 1 == last;
                    self.operand(command, is_joint(command) || !is_last && takes_and_or(command));
                }
            }
            Command::Not(command) => {
                self.put(b"! ");
                self.operand(command, matches!(**command, Command::AndOr(_)));
            }
            Command::Subshell(command) => {
                self.put(b"@ ");
                self.operand(command, matches!(**command, Command::AndOr(_)));
            }
            Command::If { condition, body } => {
                self.put(b"if(");
                self.list(condition);
                self.put(b") ");
                self.command(body);
            }
            Command::IfNot(body) => {
                self.put(b"if not ");
                self.command(body);
            }
            Command::For { name, words, body } => {
                self.put(b"for(");
                self.name(name);
                if let Some(words) = words {
                    self.put(b" in");
                    self.arguments(words);
                }
                self.put(b") ");
                self.command(body);
            }
            Command::While { condition, body } => {
                self.put(b"while(");
                self.list(condition);
                self.put(b") ");
                self.command(body);
            }
            Command::Switch { subject, cases } => {
                self.put(b"switch(");
                self.word(subject);
                self.put(b") {");
                for case in cases {
                    self.start_line();
                    self.put(b"case");
                    self.arguments(&case.patterns);
                    self.depth += 1;
                    for item in &case.body.items {
                        self.start_line();
                        self.case_item(item);
                    }
                    self.depth -= 1;
                }
                self.start_line();
                self.put(b"}");
            }
            Command::Function { names, body } => {
                self.function(names.iter().map(Vec::as_slice), body);
            }
            Command::RemoveFunction { names } => {
                self.functions(names.iter().map(Vec::as_slice));
            }
        }
    }

    /// Write a command of a case, so that it doesn't read as the start of the next.
    fn case_item(&mut self, item: &'a Item) {
        let start = self.out.len();
        self.item(item);
        let is_case = self.out[start..].strip_prefix(b"case").is_some_and(|rest| {
            rest.first().is_none_or(|&byte| !scan::is_word_byte(byte) && !b"^=".contains(&byte))
        });
        if is_case {
            self.out.splice(start..start + b"case".len(), *b"'case'");
        }
    }

    fn operand(&mut self, command: &'a Command, needs_braces: bool) {
        self.put(if needs_braces { b"{" } else { b"" });
        self.command(command);
        self.put(if needs_braces { b"}" } else { b"" });
    }

    fn pipe(&mut self, pipe: Pipe) {
        self.put(b" |");
        match pipe {
            Pipe { output: 1, input: 0 } => {}
            Pipe { output, input: 0 } => {
                self.put(b"[");
                self.put_number(output);
                self.put(b"]");
            }
            Pipe { output, input } => self.descriptors(input, Some(output)),
        }
        self.put(b" ");
    }

    fn descriptors(&mut self, first: u32, second: Option<u32>) {
        self.put(b"[");
        self.put_number(first);
        self.put(b"=");
        if let Some(second) = second {
            self.put_number(second);
        }
        self.put(b"]");
    }

    fn redirection(&mut self, redirection: &'a Redirection) {
        let (operator, default, descriptor): (&[u8], _, _) = match redirection {
            Redirection::File { mode, descriptor, .. } => {
                let operator: &[u8] = match mode {
                    Mode::Read => b"<",
                    Mode::Write => b">",
                    Mode::Append => b">>",
                    Mode::ReadWrite => b"<>",
                };
                (operator, mode.descriptor(), *descriptor)
            }
            Redirection::Here { descriptor, .. } => (b"<<", 0, *descriptor),
            Redirection::Copy { descriptor, of } => {
                self.put(b">");
                return self.descriptors(*descriptor, Some(*of));
            }
            Redirection::Close { descriptor } => {
                self.put(b">");
                return self.descriptors(*descriptor, None);
            }
        };
        self.put(operator);
        if descriptor != default {
            self.put(b"[");
            self.put_number(descriptor);
            self.put(b"]");
        }
        self.put(b" ");
        match redirection {
            Redirection::File { file, .. } => self.word(file),
            Redirection::Here { document, .. } => {
                if document.is_quoted {
                    self.quote(&document.marker);
                } else {
                    self.put(&document.marker);
                }
                self.documents.push(document);
            }
            _ => {}
        }
    }

    /// Write each of `words` after a blank.
    fn arguments(&mut self, words: &'a [Word]) {
        for word in words {
            self.put(b" ");
            self.word(word);
        }
    }

    fn list_of_words(&mut self, words: &'a [Word]) {
        self.put(b"(");
        for (index, word) in words.iter().enumerate() {
            self.put(if index > 0 { b" " } else { b"" });
            self.word(word);
        }
        self.put(b")");
    }

    fn word(&mut self, word: &'a Word) {
        match word {
            Word::Literal(literal) => self.literal(literal),
            Word::Variable { name, subscripts } => {
                self.put(b"$");
                self.variable_name(name, subscripts.is_some() && takes_subscripts(name));
                if let Some(subscripts) = subscripts {
                    self.list_of_words(subscripts);
                }
            }
            Word::Count(name) => {
                self.put(b"$#");
                self.variable_name(name, false);
            }
            Word::Joined(name) => {
                self.put(b"$\"");
                self.variable_name(name, false);
            }
            Word::Backquote(list) => {
                self.put(b"`{");
                self.list(list);
                self.put(b"}");
            }
            Word::PipeName(end, list) => {
                self.put(match end {
                    End::Output => b"<{",
                    End::Input => b">{",
                });
                self.list(list);
                self.put(b"}");
            }
            Word::Concatenation(parts) => {
                if parts.is_empty() {
                    self.put(b"()");
                }
                for (index, part) in parts.iter().enumerate() {
                    self.put(if index > 0 { b"^" } else { b"" });
                    self.wrapped(part, matches!(part, Word::Concatenation(_)));
                }
            }
            Word::List(words) => self.list_of_words(words),
        }
    }

    /// Write the word that names a variable.
    fn variable_name(&mut self, name: &'a Word, is_wrapped: bool) {
        match name {
            Word::Literal(name) if !name.bytes().iter().copied().all(scan::is_name_byte) => {
                self.quote(name.bytes());
            }
            Word::Concatenation(_) | Word::PipeName(..) => self.wrapped(name, true),
            _ => self.wrapped(name, is_wrapped),
        }
    }

    fn wrapped(&mut self, word: &'a Word, is_wrapped: bool) {
        self.put(if is_wrapped { b"(" } else { b"" });
        self.word(word);
        self.put(if is_wrapped { b")" } else { b"" });
    }

    fn literal(&mut self, literal: &Literal) {
        if literal.is_quoted() {
            self.quote(literal.bytes());
        } else {
            self.put(literal.bytes());
        }
    }

    /// Write the name that a command gives something.
    fn name(&mut self, name: &[u8]) {
        if scan::is_keyword(name) { self.quote(name) } else { self.string(name) }
    }

    /// Write bytes that are to stand for themselves.
    fn string(&mut self, bytes: &[u8]) {
        let is_pattern = bytes.iter().any(|byte| b"*?[".contains(byte));
        if is_pattern || !scan::is_unquoted(bytes) { self.quote(bytes) } else { self.put(bytes) }
    }

    fn quote(&mut self, bytes: &[u8]) {
        self.put(b"'");
        for &byte in bytes {
            self.put(if byte == b'\'' { b"''" } else { core::slice::from_ref(&byte) });
        }
        self.put(b"'");
    }
}

/// Whether subscripts after the word would be of what is in it.
pub fn takes_subscripts(word: &Word) -> bool {
    match word {
        Word::Variable { subscripts, .. } => subscripts.is_none(),
        Word::Count(name) | Word::Joined(name) => takes_subscripts(name),
        _ => false,
    }
}

/// Whether a `|` after the command would be of what is in it.
fn takes_pipe(command: &Command) -> bool {
    match command {
        Command::Not(_) | Command::Subshell(_) => true,
        Command::Scoped(scoped) => takes_pipe(&scoped.command),
        _ => takes_and_or(command),
    }
}

/// Whether a `&&` or `||` after the command would be of what is in it.
fn takes_and_or(command: &Command) -> bool {
    match command {
        Command::If { .. } | Command::IfNot(_) | Command::For { .. } | Command::While { .. } => {
            true
        }
        Command::Not(command) | Command::Subshell(command) => takes_and_or(command),
        Command::Scoped(scoped) => takes_and_or(&scoped.command),
        Command::Pipeline(pipeline) => {
            takes_and_or(pipeline.rest.last().map_or(&*pipeline.first, |(_, last)| last))
        }
        _ => false,
    }
}
