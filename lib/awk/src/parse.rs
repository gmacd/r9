//! From the words of a program to its instructions.
//!
//! The instructions are made as the program is read, those of an operand before those of its
//! operator.  What has to be done later than it is written is cut out and put behind.
//!
//! Whether a name is an array shows in how it is used.  A name that is only the argument of a
//! function is what the function's parameter is, and that may be read later, so the kinds of all
//! names are settled at the end.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::Error;
use crate::code::{
    Code, Function, Global, Instruction, Op, Place, Program, SPECIALS, Source, SplitBy, Target,
    Variable,
};
use crate::scan::{Arithmetic, Builtin, Comparison, Keyword, Scanner, Token};
use crate::text::compile;

/// How deep statements and expressions can be within each other.
pub const MAX_DEPTH: usize = 200;

/// How strongly operators hold their operands, from the weakest.
mod level {
    pub const OR: u8 = 1;
    pub const AND: u8 = 2;
    pub const COMPARE: u8 = 3;
    pub const CONCATENATE: u8 = 4;
    pub const ADD: u8 = 5;
    pub const MULTIPLY: u8 = 6;
}

/// Read a program.  With `is_safe` it can't have commands or name files.
pub fn parse(text: &[u8], is_safe: bool) -> Result<Program, Error> {
    let mut parser = Parser::new(text, is_safe)?;
    parser.program()?;
    parser.finish()
}

/// What a name is, as far as that is known.  Names that must be the same are linked, each to
/// another until one that is linked to itself.
struct Name {
    text: Vec<u8>,
    link: usize,
    is_array: Option<bool>,
    /// The line that it is first in.
    line: u32,
}

#[derive(Default)]
struct Called {
    name: Vec<u8>,
    /// The line that it is first in.
    line: u32,
    /// Its first parameter among the names, and how many there are, once it is defined.
    parameters: Option<(usize, usize)>,
    code: Code,
}

/// A call of a function, with the name that each argument is if it is one.
struct Call {
    function: usize,
    arguments: Vec<Option<usize>>,
    line: u32,
}

/// The jumps out of a loop, and to its next round, which are still to be set.
#[derive(Default)]
struct Loop {
    breaks: Vec<usize>,
    continues: Vec<usize>,
}

/// What kind of code is being read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Rule,
    BeginOrEnd,
    Function,
}

struct Parser<'a> {
    scanner: Scanner<'a>,
    token: Token<'a>,
    /// Where the token starts, and its line.
    start: usize,
    line: u32,
    is_safe: bool,
    /// The code that is being made.
    code: Code,
    names: Vec<Name>,
    /// The name that each global is.
    globals: Vec<usize>,
    global_numbers: BTreeMap<&'a [u8], u32>,
    functions: Vec<Called>,
    function_numbers: BTreeMap<&'a [u8], u32>,
    calls: Vec<Call>,
    parameters: Vec<&'a [u8]>,
    first_parameter: usize,
    program: Program,
    loops: Vec<Loop>,
    part: Part,
    depth: usize,
    /// Whether `>` and `|` are where output goes.
    is_output: bool,
    /// Where the code of a `print` starts that begins with a parenthesis, so that a list in it can be
    /// all that is printed.
    list_start: Option<usize>,
    /// How many values that list has.
    list: Option<u32>,
    /// Whether the last word was a `}`, after which another item can follow at once.
    is_after_brace: bool,
}

impl<'a> Parser<'a> {
    fn new(text: &'a [u8], is_safe: bool) -> Result<Parser<'a>, Error> {
        let program = Program {
            begin: Code::new(),
            rules: Code::new(),
            end: Code::new(),
            functions: Vec::new(),
            globals: Vec::new(),
            texts: Vec::new(),
            regexps: Vec::new(),
            ranges: 0,
        };
        let mut parser = Parser {
            scanner: Scanner::new(text),
            token: Token::Newline,
            start: 0,
            line: 1,
            is_safe,
            code: Code::new(),
            names: Vec::new(),
            globals: Vec::new(),
            global_numbers: BTreeMap::new(),
            functions: Vec::new(),
            function_numbers: BTreeMap::new(),
            calls: Vec::new(),
            parameters: Vec::new(),
            first_parameter: 0,
            program,
            loops: Vec::new(),
            part: Part::Rule,
            depth: 0,
            is_output: false,
            list_start: None,
            list: None,
            is_after_brace: false,
        };
        for (name, is_array) in SPECIALS {
            parser.global(name);
            parser.names.last_mut().expect("a name was added").is_array = Some(is_array);
        }
        parser.advance()?;
        Ok(parser)
    }

    fn advance(&mut self) -> Result<(), Error> {
        self.scanner.skip_blanks();
        self.start = self.scanner.offset();
        self.line = self.scanner.line;
        self.is_after_brace = self.token == Token::RightBrace;
        self.token = self.scanner.next()?;
        Ok(())
    }

    /// Go on if the word is `token`, and say whether it was.
    fn accept(&mut self, token: &Token) -> Result<bool, Error> {
        let is_there = self.token == *token;
        if is_there {
            self.advance()?;
        }
        Ok(is_there)
    }

    fn expect(&mut self, token: &Token) -> Result<(), Error> {
        if self.accept(token)? { Ok(()) } else { Err(self.unexpected()) }
    }

    fn skip_newlines(&mut self) -> Result<(), Error> {
        while self.accept(&Token::Newline)? {}
        Ok(())
    }

    /// The error that the word can't stand where it does.
    fn unexpected(&self) -> Error {
        match self.token {
            Token::End => self.error("syntax error at the end of the program"),
            Token::Newline => self.error("syntax error at the end of the line"),
            _ => {
                let word = String::from_utf8_lossy(self.scanner.since(self.start));
                self.error(&format!("syntax error at {word}"))
            }
        }
    }

    fn error(&self, what: &str) -> Error {
        Error::at(self.line, what)
    }

    fn emit(&mut self, op: Op) {
        self.code.push(Instruction { op, line: self.line });
    }

    /// Add a jump that is still to be set, and return where it is.
    fn jump(&mut self, op: fn(i32) -> Op) -> usize {
        self.emit(op(0));
        self.code.len() - 1
    }

    /// Have the jump at `from` go to `to`.
    fn set_jump(&mut self, from: usize, to: usize) {
        let distance = to as i32 - (from as i32 + 1);
        match &mut self.code[from].op {
            Op::Jump(by) | Op::JumpIfFalse(by) | Op::NextKey(_, by) | Op::JumpInRange(_, by) => {
                *by = distance;
            }
            _ => {}
        }
    }

    /// Have the jump at `from` go to what comes next.
    fn land(&mut self, from: usize) {
        self.set_jump(from, self.code.len());
    }

    fn jump_back(&mut self, to: usize) {
        let from = self.jump(Op::Jump);
        self.set_jump(from, to);
    }

    /// Do `inner`, unless that would be too deep.
    fn within<T>(&mut self, inner: impl FnOnce(&mut Self) -> Result<T, Error>) -> Result<T, Error> {
        if self.depth == MAX_DEPTH {
            return Err(self.error("too much within each other"));
        }
        self.depth += 1;
        let result = inner(self);
        self.depth -= 1;
        result
    }

    /// Do `inner`, where `>` compares.
    fn enclosed<T>(
        &mut self,
        inner: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let is_output = core::mem::replace(&mut self.is_output, false);
        let result = self.within(inner);
        self.is_output = is_output;
        result
    }

    fn global(&mut self, name: &'a [u8]) -> u32 {
        if let Some(&number) = self.global_numbers.get(name) {
            return number;
        }
        let number = self.globals.len() as u32;
        self.global_numbers.insert(name, number);
        self.globals.push(self.names.len());
        self.add_name(name);
        number
    }

    fn add_name(&mut self, name: &[u8]) {
        self.names.push(Name {
            text: name.into(),
            link: self.names.len(),
            is_array: None,
            line: self.line,
        });
    }

    fn function(&mut self, name: &'a [u8]) -> usize {
        let next = self.functions.len();
        let number = *self.function_numbers.entry(name).or_insert(next as u32) as usize;
        if number == next {
            self.functions.push(Called { name: name.into(), line: self.line, ..Called::default() });
        }
        number
    }

    fn variable(&mut self, name: &'a [u8]) -> Variable {
        match self.parameters.iter().position(|parameter| *parameter == name) {
            Some(number) => Variable::Local(number as u32),
            None => Variable::Global(self.global(name)),
        }
    }

    /// The name that `variable` is.
    fn name_of(&self, variable: Variable) -> usize {
        match variable {
            Variable::Global(number) => self.globals[number as usize],
            Variable::Local(number) => self.first_parameter + number as usize,
        }
    }

    fn root(&self, mut name: usize) -> usize {
        while self.names[name].link != name {
            name = self.names[name].link;
        }
        name
    }

    /// Have `name` be an array, or none.
    fn settle(&mut self, name: usize, is_array: bool, line: u32) -> Result<(), Error> {
        let root = self.root(name);
        match self.names[root].is_array {
            Some(known) if known != is_array => {
                let name = String::from_utf8_lossy(&self.names[name].text);
                Err(Error::at(line, &format!("{name} is both an array and a variable")))
            }
            _ => {
                self.names[root].is_array = Some(is_array);
                Ok(())
            }
        }
    }

    fn scalar(&mut self, name: &'a [u8]) -> Result<Variable, Error> {
        let variable = self.variable(name);
        self.settle(self.name_of(variable), false, self.line)?;
        Ok(variable)
    }

    /// Take the name of an array.
    fn array(&mut self) -> Result<Variable, Error> {
        let Token::Name(name) = self.token else { return Err(self.unexpected()) };
        let variable = self.variable(name);
        self.settle(self.name_of(variable), true, self.line)?;
        self.advance()?;
        Ok(variable)
    }

    fn regexp(&mut self, pattern: &[u8]) -> Result<u32, Error> {
        let regexp = compile(pattern).map_err(|err| {
            let pattern = String::from_utf8_lossy(pattern);
            self.error(&format!("{} in /{pattern}/", err.as_str()))
        })?;
        self.program.regexps.push(regexp);
        Ok(self.program.regexps.len() as u32 - 1)
    }
}

/// Items and statements.
impl<'a> Parser<'a> {
    fn program(&mut self) -> Result<(), Error> {
        loop {
            while matches!(self.token, Token::Newline | Token::Semicolon) {
                self.advance()?;
            }
            match self.token {
                Token::End => return Ok(()),
                Token::Keyword(Keyword::Begin) => {
                    self.advance()?;
                    let code = self.item(Part::BeginOrEnd, Self::block)?;
                    self.program.begin.extend(code);
                }
                Token::Keyword(Keyword::End) => {
                    self.advance()?;
                    let code = self.item(Part::BeginOrEnd, Self::block)?;
                    self.program.end.extend(code);
                }
                Token::Keyword(Keyword::Function) => self.definition()?,
                _ => {
                    let code = self.item(Part::Rule, Self::rule)?;
                    self.program.rules.extend(code);
                }
            }
            if !matches!(self.token, Token::End | Token::Newline | Token::Semicolon)
                && !self.is_after_brace
            {
                return Err(self.unexpected());
            }
        }
    }

    /// The code that `inner` reads.
    fn item(
        &mut self,
        part: Part,
        inner: fn(&mut Self) -> Result<(), Error>,
    ) -> Result<Code, Error> {
        self.part = part;
        inner(self)?;
        Ok(core::mem::take(&mut self.code))
    }

    fn rule(&mut self) -> Result<(), Error> {
        let mut skip = None;
        if self.token != Token::LeftBrace {
            self.expression()?;
            if self.accept(&Token::Comma)? {
                self.skip_newlines()?;
                let range = self.program.ranges as u32;
                self.program.ranges += 1;
                let begun = Instruction { op: Op::JumpInRange(range, 0), line: self.line };
                self.code.insert(0, begun);
                skip = Some(self.jump(Op::JumpIfFalse));
                self.emit(Op::SetRange(range, true));
                self.land(0);
                self.expression()?;
                let goes_on = self.jump(Op::JumpIfFalse);
                self.emit(Op::SetRange(range, false));
                self.land(goes_on);
            } else {
                skip = Some(self.jump(Op::JumpIfFalse));
            }
        }
        if self.token == Token::LeftBrace {
            self.block()?;
        } else {
            self.emit(Op::Number(0.0));
            self.emit(Op::Get(Place::Field));
            self.emit(Op::Print { count: 1, target: None });
        }
        if let Some(skip) = skip {
            self.land(skip);
        }
        Ok(())
    }

    fn definition(&mut self) -> Result<(), Error> {
        self.advance()?;
        let (Token::Called(name) | Token::Name(name)) = self.token else {
            return Err(self.unexpected());
        };
        let function = self.function(name);
        if self.functions[function].parameters.is_some() {
            let name = String::from_utf8_lossy(name);
            return Err(self.error(&format!("the function {name} is defined twice")));
        }
        self.advance()?;
        self.expect(&Token::LeftParenthesis)?;
        while self.token != Token::RightParenthesis {
            if !self.parameters.is_empty() {
                self.expect(&Token::Comma)?;
                self.skip_newlines()?;
            }
            let Token::Name(parameter) = self.token else { return Err(self.unexpected()) };
            if self.parameters.contains(&parameter) {
                return Err(self.error("a parameter is there twice"));
            }
            self.parameters.push(parameter);
            self.advance()?;
        }
        self.advance()?;
        self.skip_newlines()?;
        self.first_parameter = self.names.len();
        for parameter in self.parameters.clone() {
            self.add_name(parameter);
        }
        self.functions[function].parameters = Some((self.first_parameter, self.parameters.len()));
        let mut code = self.item(Part::Function, Self::block)?;
        for op in [Op::Unset, Op::Return] {
            code.push(Instruction { op, line: self.line });
        }
        self.functions[function].code = code;
        self.parameters.clear();
        Ok(())
    }

    /// Statements in braces.
    fn block(&mut self) -> Result<(), Error> {
        self.expect(&Token::LeftBrace)?;
        loop {
            while matches!(self.token, Token::Newline | Token::Semicolon) {
                self.advance()?;
            }
            if self.accept(&Token::RightBrace)? {
                return Ok(());
            }
            self.statement()?;
        }
    }

    fn statement(&mut self) -> Result<(), Error> {
        self.within(Self::any_statement)
    }

    fn any_statement(&mut self) -> Result<(), Error> {
        match self.token {
            Token::LeftBrace => return self.block(),
            Token::Semicolon => return self.advance(),
            Token::Keyword(Keyword::If) => return self.if_statement(),
            Token::Keyword(Keyword::While) => {
                self.advance()?;
                let start = self.code.len();
                let end = self.condition()?;
                self.skip_newlines()?;
                self.body(|parser| {
                    parser.jump_back(start);
                    Ok(start)
                })?;
                self.land(end);
                self.settle_breaks(self.code.len());
                return Ok(());
            }
            Token::Keyword(Keyword::For) => return self.for_statement(),
            Token::Keyword(Keyword::Do) => {
                self.advance()?;
                self.skip_newlines()?;
                let start = self.code.len();
                self.body(|parser| {
                    while matches!(parser.token, Token::Newline | Token::Semicolon) {
                        parser.advance()?;
                    }
                    parser.expect(&Token::Keyword(Keyword::While))?;
                    let next = parser.code.len();
                    let end = parser.condition()?;
                    parser.jump_back(start);
                    parser.land(end);
                    Ok(next)
                })?;
                self.settle_breaks(self.code.len());
            }
            _ => self.simple_statement()?,
        }
        self.end_of_statement()
    }

    fn end_of_statement(&mut self) -> Result<(), Error> {
        match self.token {
            Token::Semicolon | Token::Newline => self.advance(),
            Token::RightBrace => Ok(()),
            _ => Err(self.unexpected()),
        }
    }

    /// A condition in parentheses, and return the jump that is done if it is false.
    fn condition(&mut self) -> Result<usize, Error> {
        self.expect(&Token::LeftParenthesis)?;
        self.expression()?;
        self.expect(&Token::RightParenthesis)?;
        Ok(self.jump(Op::JumpIfFalse))
    }

    /// The body of a loop, and then what `after` reads or adds, which returns where the next round
    /// goes on.  The jumps out of the loop stay for [`Parser::settle_breaks`].
    fn body(&mut self, after: impl FnOnce(&mut Self) -> Result<usize, Error>) -> Result<(), Error> {
        self.loops.push(Loop::default());
        self.statement()?;
        let next = after(self)?;
        for jump in core::mem::take(&mut self.loops.last_mut().expect("it was added").continues) {
            self.set_jump(jump, next);
        }
        Ok(())
    }

    /// End the loop, whose jumps out of it go to `end`.
    fn settle_breaks(&mut self, end: usize) {
        for jump in self.loops.pop().expect("a loop was begun").breaks {
            self.set_jump(jump, end);
        }
    }

    fn if_statement(&mut self) -> Result<(), Error> {
        let mut ends = Vec::new();
        loop {
            self.advance()?;
            let otherwise = self.condition()?;
            self.skip_newlines()?;
            self.statement()?;
            if !self.accept_else()? {
                self.land(otherwise);
                break;
            }
            ends.push(self.jump(Op::Jump));
            self.land(otherwise);
            self.skip_newlines()?;
            if self.token != Token::Keyword(Keyword::If) {
                self.statement()?;
                break;
            }
        }
        for end in ends {
            self.land(end);
        }
        Ok(())
    }

    /// Go on behind an `else`, if one follows after ends of statements.
    fn accept_else(&mut self) -> Result<bool, Error> {
        let before = (self.scanner, self.token.clone(), self.start, self.line);
        while matches!(self.token, Token::Newline | Token::Semicolon) {
            self.advance()?;
        }
        if self.accept(&Token::Keyword(Keyword::Else))? {
            return Ok(true);
        }
        (self.scanner, self.token, self.start, self.line) = before;
        Ok(false)
    }

    fn for_statement(&mut self) -> Result<(), Error> {
        self.advance()?;
        self.expect(&Token::LeftParenthesis)?;
        if let Some(name) = self.name_before_in()? {
            let variable = self.scalar(name)?;
            let array = self.array()?;
            self.expect(&Token::RightParenthesis)?;
            self.skip_newlines()?;
            self.emit(Op::Keys(array));
            let start = self.code.len();
            self.emit(Op::NextKey(variable, 0));
            self.body(|parser| {
                parser.jump_back(start);
                Ok(start)
            })?;
            self.land(start);
            self.settle_breaks(self.code.len());
            self.emit(Op::EndKeys);
            return Ok(());
        }
        if self.token != Token::Semicolon {
            self.for_part()?;
        }
        self.expect(&Token::Semicolon)?;
        self.skip_newlines()?;
        let start = self.code.len();
        let mut end = None;
        if self.token != Token::Semicolon {
            self.expression()?;
            end = Some(self.jump(Op::JumpIfFalse));
        }
        self.expect(&Token::Semicolon)?;
        self.skip_newlines()?;
        let step_start = self.code.len();
        if self.token != Token::RightParenthesis {
            self.for_part()?;
        }
        let step = self.code.split_off(step_start);
        self.expect(&Token::RightParenthesis)?;
        self.skip_newlines()?;
        self.body(|parser| {
            let next = parser.code.len();
            parser.code.extend(step);
            parser.jump_back(start);
            Ok(next)
        })?;
        if let Some(end) = end {
            self.land(end);
        }
        self.settle_breaks(self.code.len());
        Ok(())
    }

    /// The name that an `in` and another name follow and then the end of the parenthesis, and go
    /// on behind the `in`.
    fn name_before_in(&mut self) -> Result<Option<&'a [u8]>, Error> {
        let Token::Name(name) = self.token else { return Ok(None) };
        let mut ahead = self.scanner;
        let is_loop = ahead.next()? == Token::Keyword(Keyword::In)
            && matches!(ahead.next()?, Token::Name(_))
            && ahead.next()? == Token::RightParenthesis;
        if is_loop {
            self.advance()?;
            self.advance()?;
        }
        Ok(is_loop.then_some(name))
    }

    /// Whether a statement ends here.
    fn is_end(&self) -> bool {
        matches!(
            self.token,
            Token::Semicolon | Token::Newline | Token::RightBrace | Token::RightParenthesis
        )
    }

    /// What a `for` does first or in each round, which can't go elsewhere.
    fn for_part(&mut self) -> Result<(), Error> {
        use Keyword::{Break, Continue, Exit, Next, NextFile, Return};
        if let Token::Keyword(Break | Continue | Exit | Next | NextFile | Return) = self.token {
            return Err(self.unexpected());
        }
        self.simple_statement()
    }

    /// A statement that has no others in it.
    fn simple_statement(&mut self) -> Result<(), Error> {
        let Token::Keyword(keyword) = self.token else {
            self.expression()?;
            self.emit(Op::Pop);
            return Ok(());
        };
        match keyword {
            Keyword::Print | Keyword::Printf => return self.print(keyword == Keyword::Printf),
            Keyword::Getline => {
                self.expression()?;
                self.emit(Op::Pop);
                return Ok(());
            }
            Keyword::Break | Keyword::Continue => {
                if self.loops.is_empty() {
                    return Err(self.error("break or continue outside a loop"));
                }
                let jump = self.jump(Op::Jump);
                let around = self.loops.last_mut().expect("there is a loop");
                match keyword {
                    Keyword::Break => around.breaks.push(jump),
                    _ => around.continues.push(jump),
                }
            }
            Keyword::Next | Keyword::NextFile => {
                if self.part != Part::Rule {
                    return Err(self.error("next outside the rules for records"));
                }
                self.emit(if keyword == Keyword::Next { Op::Next } else { Op::NextFile });
            }
            Keyword::Exit => {
                self.advance()?;
                let has_status = !self.is_end();
                if has_status {
                    self.expression()?;
                }
                self.emit(Op::Exit { has_status });
                return Ok(());
            }
            Keyword::Return => {
                if self.part != Part::Function {
                    return Err(self.error("return outside a function"));
                }
                self.advance()?;
                if self.is_end() {
                    self.emit(Op::Unset);
                } else {
                    self.expression()?;
                }
                self.emit(Op::Return);
                return Ok(());
            }
            Keyword::Delete => {
                self.advance()?;
                let array = self.array()?;
                if self.token == Token::LeftBracket {
                    self.subscript()?;
                    self.emit(Op::Delete(array));
                } else {
                    self.emit(Op::DeleteAll(array));
                }
                return Ok(());
            }
            _ => return Err(self.unexpected()),
        }
        self.advance()
    }

    fn print(&mut self, is_format: bool) -> Result<(), Error> {
        self.advance()?;
        self.is_output = true;
        let mut count = 0;
        if !self.is_end() && self.target().is_none() {
            let is_enclosed = self.token == Token::LeftParenthesis;
            self.list_start = is_enclosed.then_some(self.code.len());
            self.expression()?;
            self.list_start = None;
            count = 1;
            if let Some(len) = self.list.take() {
                count = len;
            } else {
                while self.accept(&Token::Comma)? {
                    self.skip_newlines()?;
                    self.expression()?;
                    count += 1;
                }
            }
        }
        self.is_output = false;
        if count == 0 {
            if is_format {
                return Err(self.error("printf without a format"));
            }
            self.emit(Op::Number(0.0));
            self.emit(Op::Get(Place::Field));
            count = 1;
        }
        let target = self.target();
        if target.is_some() {
            self.refuse_if_safe()?;
            self.advance()?;
            self.binary(level::ADD)?;
        }
        if !self.is_end() {
            return Err(self.unexpected());
        }
        self.emit(if is_format {
            Op::Printf { count, target }
        } else {
            Op::Print { count, target }
        });
        Ok(())
    }

    /// Where output goes if the word says that.
    fn target(&self) -> Option<Target> {
        match self.token {
            Token::Compare(Comparison::Greater) => Some(Target::File),
            Token::Append => Some(Target::Append),
            Token::Pipe => Some(Target::Command),
            _ => None,
        }
    }

    fn refuse_if_safe(&self) -> Result<(), Error> {
        if self.is_safe { Err(self.error("commands and files aren't allowed")) } else { Ok(()) }
    }
}

/// Expressions.
impl<'a> Parser<'a> {
    fn expression(&mut self) -> Result<(), Error> {
        self.within(|parser| {
            parser.binary(level::OR)?;
            if !parser.accept(&Token::Question)? {
                return Ok(());
            }
            let otherwise = parser.jump(Op::JumpIfFalse);
            parser.expression()?;
            parser.expect(&Token::Colon)?;
            let end = parser.jump(Op::Jump);
            parser.land(otherwise);
            parser.expression()?;
            parser.land(end);
            Ok(())
        })
    }

    /// Operands and the operators between them that hold at least as strongly as `least`.
    fn binary(&mut self, least: u8) -> Result<(), Error> {
        self.unary()?;
        let mut most = level::MULTIPLY;
        loop {
            if self.list.is_some() {
                return if self.is_end() || self.target().is_some() {
                    Ok(())
                } else {
                    Err(self.unexpected())
                };
            }
            let level = self.level();
            if level < least || level > most || level == 0 {
                return Ok(());
            }
            most = level;
            match self.token.clone() {
                Token::Or => {
                    let otherwise = self.jump(Op::JumpIfFalse);
                    self.emit(Op::Number(1.0));
                    let end = self.jump(Op::Jump);
                    self.land(otherwise);
                    self.operand(level + 1)?;
                    self.emit(Op::Truth);
                    self.land(end);
                }
                Token::And => {
                    let otherwise = self.jump(Op::JumpIfFalse);
                    self.operand(level + 1)?;
                    self.emit(Op::Truth);
                    let end = self.jump(Op::Jump);
                    self.land(otherwise);
                    self.emit(Op::Number(0.0));
                    self.land(end);
                }
                Token::Pipe => {
                    self.refuse_if_safe()?;
                    self.advance()?;
                    self.expect(&Token::Keyword(Keyword::Getline))?;
                    let place = self.optional_place()?;
                    self.emit(Op::Getline(Source::Command, place));
                }
                Token::Compare(comparison) => {
                    self.operand(level + 1)?;
                    self.emit(Op::Compare(comparison));
                    most = level - 1;
                }
                Token::Matches { is_negated } => {
                    self.advance()?;
                    let start = self.code.len();
                    let is_regexp = self.is_regexp();
                    if is_regexp {
                        self.primary()?;
                    } else {
                        self.binary(level + 1)?;
                    }
                    let op = match self.take_regexp(start) {
                        Some(regexp) => Op::MatchesRegexp { regexp, is_negated },
                        None => Op::Matches { is_negated },
                    };
                    self.emit(op);
                    most = if is_regexp { level::CONCATENATE } else { level - 1 };
                }
                Token::Keyword(Keyword::In) => {
                    self.advance()?;
                    let array = self.array()?;
                    self.emit(Op::Subscript(1));
                    self.emit(Op::In(array));
                    most = level - 1;
                }
                Token::Arithmetic(arithmetic) => {
                    self.operand(level + 1)?;
                    self.emit(Op::Arithmetic(arithmetic));
                }
                _ => {
                    self.binary(level + 1)?;
                    self.emit(Op::Concatenate);
                }
            }
        }
    }

    /// Go past an operator, and take its right side.
    fn operand(&mut self, least: u8) -> Result<(), Error> {
        self.advance()?;
        if least <= level::COMPARE {
            self.skip_newlines()?;
        }
        self.binary(least)
    }

    /// How strongly the word holds as an operator, or 0 if it is none here.
    fn level(&self) -> u8 {
        match &self.token {
            Token::Or => level::OR,
            Token::And => level::AND,
            Token::Compare(Comparison::Greater) if self.is_output => 0,
            Token::Pipe => {
                let is_getline = self
                    .scanner
                    .clone()
                    .next()
                    .is_ok_and(|token| token == Token::Keyword(Keyword::Getline));
                if is_getline && !self.is_output { level::COMPARE } else { 0 }
            }
            Token::Compare(_) | Token::Matches { .. } | Token::Keyword(Keyword::In) => {
                level::COMPARE
            }
            Token::Arithmetic(Arithmetic::Add | Arithmetic::Subtract) => level::ADD,
            Token::Arithmetic(Arithmetic::Power) => 0,
            Token::Arithmetic(_) => level::MULTIPLY,
            Token::Number(_)
            | Token::String(_)
            | Token::Name(_)
            | Token::Called(_)
            | Token::Builtin(_)
            | Token::Dollar
            | Token::Not
            | Token::LeftParenthesis
            | Token::Increment
            | Token::Decrement => level::CONCATENATE,
            _ => 0,
        }
    }

    /// Whether an operand that starts here is a regular expression.
    fn is_regexp(&self) -> bool {
        matches!(
            self.token,
            Token::Arithmetic(Arithmetic::Divide) | Token::Assign(Some(Arithmetic::Divide))
        )
    }

    /// The expression that all of the code from `start` on matches the record with, which is taken
    /// away.
    fn take_regexp(&mut self, start: usize) -> Option<u32> {
        let [Instruction { op: Op::RecordMatches(regexp), .. }] = self.code[start..] else {
            return None;
        };
        self.code.truncate(start);
        Some(regexp)
    }

    fn unary(&mut self) -> Result<(), Error> {
        let op = match self.token {
            Token::Not => Op::Not,
            Token::Arithmetic(Arithmetic::Subtract) => Op::Negate,
            Token::Arithmetic(Arithmetic::Add) => Op::Plus,
            _ => return self.power(),
        };
        self.advance()?;
        self.within(Self::unary)?;
        self.emit(op);
        Ok(())
    }

    fn power(&mut self) -> Result<(), Error> {
        self.primary()?;
        if self.list.is_none() && self.accept(&Token::Arithmetic(Arithmetic::Power))? {
            self.within(Self::unary)?;
            self.emit(Op::Arithmetic(Arithmetic::Power));
        }
        Ok(())
    }

    fn primary(&mut self) -> Result<(), Error> {
        match self.token.clone() {
            Token::Number(number) => {
                self.advance()?;
                self.emit(Op::Number(number));
            }
            Token::String(string) => {
                self.advance()?;
                self.program.texts.push(string.into());
                self.emit(Op::Text(self.program.texts.len() as u32 - 1));
            }
            Token::Arithmetic(Arithmetic::Divide) => self.regexp_operand(b"")?,
            Token::Assign(Some(Arithmetic::Divide)) => self.regexp_operand(b"=")?,
            Token::Name(_) | Token::Dollar => {
                let start = self.code.len();
                let place = self.place()?;
                self.after_place(start, place)?;
            }
            Token::Increment | Token::Decrement => {
                let by = self.step()?;
                let place = self.place()?;
                self.emit(Op::Step { place, by, is_old: false });
            }
            Token::Called(name) => self.call(name)?,
            Token::Builtin(builtin) => self.builtin(builtin)?,
            Token::LeftParenthesis => self.parentheses()?,
            Token::Keyword(Keyword::Getline) => {
                self.advance()?;
                let place = self.optional_place()?;
                let mut source = Source::Operands;
                if self.accept(&Token::Compare(Comparison::Less))? {
                    self.refuse_if_safe()?;
                    self.within(|parser| parser.binary(level::ADD))?;
                    source = Source::File;
                }
                self.emit(Op::Getline(source, place));
            }
            _ => return Err(self.unexpected()),
        }
        Ok(())
    }

    /// Take a `++` or `--`, and return what it adds.
    fn step(&mut self) -> Result<i8, Error> {
        let by = if self.token == Token::Increment { 1 } else { -1 };
        self.advance()?;
        Ok(by)
    }

    /// The rest of a regular expression whose first `/` was read, with `start` after it.
    fn regexp_operand(&mut self, start: &[u8]) -> Result<(), Error> {
        let rest = self.scanner.regexp()?;
        let regexp = self.regexp(&[start, rest].concat())?;
        self.advance()?;
        self.emit(Op::RecordMatches(regexp));
        Ok(())
    }

    /// What follows a place whose code is that from `start` on: an assignment, a `++` or nothing.
    fn after_place(&mut self, start: usize, place: Place) -> Result<(), Error> {
        match self.token {
            Token::Assign(arithmetic) => {
                self.advance()?;
                let own = self.code.split_off(start);
                self.expression()?;
                self.code.extend(own);
                self.emit(match arithmetic {
                    Some(arithmetic) => Op::Modify(place, arithmetic),
                    None => Op::Set(place),
                });
            }
            Token::Increment | Token::Decrement => {
                let by = self.step()?;
                self.emit(Op::Step { place, by, is_old: true });
            }
            _ => self.emit(Op::Get(place)),
        }
        Ok(())
    }

    fn optional_place(&mut self) -> Result<Option<Place>, Error> {
        match self.token {
            Token::Name(_) | Token::Dollar => self.place().map(Some),
            _ => Ok(None),
        }
    }

    /// A variable, element or field, with the code for its subscript or number.
    fn place(&mut self) -> Result<Place, Error> {
        match self.token {
            Token::Name(name) => {
                let mut ahead = self.scanner;
                if ahead.next().is_ok_and(|token| token == Token::LeftBracket) {
                    let array = self.array()?;
                    self.subscript()?;
                    return Ok(Place::Element(array));
                }
                let variable = self.scalar(name)?;
                self.advance()?;
                Ok(Place::Variable(variable))
            }
            Token::Dollar => {
                self.advance()?;
                self.within(Self::field_number)?;
                Ok(Place::Field)
            }
            _ => Err(self.unexpected()),
        }
    }

    /// What follows a `$`, which holds more strongly than all operators but those before an operand.
    fn field_number(&mut self) -> Result<(), Error> {
        let op = match self.token {
            Token::Name(_) | Token::Dollar => {
                let place = self.place()?;
                self.emit(Op::Get(place));
                return Ok(());
            }
            Token::Not => Op::Not,
            Token::Arithmetic(Arithmetic::Subtract) => Op::Negate,
            Token::Arithmetic(Arithmetic::Add) => Op::Plus,
            _ => return self.primary(),
        };
        self.advance()?;
        self.within(Self::field_number)?;
        self.emit(op);
        Ok(())
    }

    /// Subscripts in brackets, as one.
    fn subscript(&mut self) -> Result<(), Error> {
        self.expect(&Token::LeftBracket)?;
        let count = self.enclosed(|parser| parser.list_until(&Token::RightBracket))?;
        if count == 0 {
            return Err(self.error("an element without a subscript"));
        }
        self.emit(Op::Subscript(count));
        Ok(())
    }

    /// Expressions with commas between them, up to `end`, and how many there are.
    fn list_until(&mut self, end: &Token) -> Result<u32, Error> {
        let mut count = 0;
        while !self.accept(end)? {
            if count > 0 {
                self.expect(&Token::Comma)?;
                self.skip_newlines()?;
            }
            self.expression()?;
            count += 1;
        }
        Ok(count)
    }

    /// An expression in parentheses, or a list of them, which only `in` or the end of a `print` can
    /// follow.
    fn parentheses(&mut self) -> Result<(), Error> {
        let is_print = self.is_output && self.list_start == Some(self.code.len());
        self.advance()?;
        let count = self.enclosed(|parser| parser.list_until(&Token::RightParenthesis))?;
        match count {
            0 => Err(self.unexpected()),
            1 => Ok(()),
            _ if self.accept(&Token::Keyword(Keyword::In))? => {
                let array = self.array()?;
                self.emit(Op::Subscript(count));
                self.emit(Op::In(array));
                Ok(())
            }
            _ if is_print => {
                self.list = Some(count);
                Ok(())
            }
            _ => Err(self.unexpected()),
        }
    }

    fn call(&mut self, name: &'a [u8]) -> Result<(), Error> {
        let line = self.line;
        let function = self.function(name);
        self.advance()?;
        self.advance()?;
        let arguments = self.enclosed(|parser| {
            let mut arguments = Vec::new();
            while !parser.accept(&Token::RightParenthesis)? {
                if !arguments.is_empty() {
                    parser.expect(&Token::Comma)?;
                    parser.skip_newlines()?;
                }
                let lone = parser.lone_name()?;
                match lone {
                    Some(variable) => parser.emit(Op::Argument(variable)),
                    None => parser.expression()?,
                }
                arguments.push(lone.map(|variable| parser.name_of(variable)));
            }
            Ok(arguments)
        })?;
        self.emit(Op::Call { function: function as u32, count: arguments.len() as u32 });
        self.calls.push(Call { function, arguments, line });
        Ok(())
    }

    /// Take a name that is all of an argument.
    fn lone_name(&mut self) -> Result<Option<Variable>, Error> {
        let Token::Name(name) = self.token else { return Ok(None) };
        let mut ahead = self.scanner;
        if !matches!(ahead.next(), Ok(Token::Comma | Token::RightParenthesis)) {
            return Ok(None);
        }
        let variable = self.variable(name);
        self.advance()?;
        Ok(Some(variable))
    }

    fn builtin(&mut self, builtin: Builtin) -> Result<(), Error> {
        self.advance()?;
        if self.token != Token::LeftParenthesis {
            if builtin != Builtin::Length {
                return Err(self.unexpected());
            }
            self.emit(Op::Builtin { builtin, count: 0 });
            return Ok(());
        }
        if builtin == Builtin::System {
            self.refuse_if_safe()?;
        }
        self.advance()?;
        self.enclosed(|parser| parser.arguments(builtin))
    }

    /// The arguments of `builtin` and the end of their parenthesis.
    fn arguments(&mut self, builtin: Builtin) -> Result<(), Error> {
        let (least, most) = match builtin {
            Builtin::Length | Builtin::Srand | Builtin::Fflush => (0, 1),
            Builtin::Rand => (0, 0),
            Builtin::Atan2 | Builtin::Index => (2, 2),
            Builtin::Substr => (2, 3),
            Builtin::Sprintf => (1, u32::MAX),
            Builtin::Match => return self.find(),
            Builtin::Split => return self.split(),
            Builtin::Sub | Builtin::Gsub => return self.substitute(builtin == Builtin::Gsub),
            _ => (1, 1),
        };
        if builtin == Builtin::Length
            && let Some(variable) = self.lone_name()?
        {
            self.expect(&Token::RightParenthesis)?;
            self.emit(Op::LengthOf(variable));
            return Ok(());
        }
        let count = self.list_until(&Token::RightParenthesis)?;
        if !(least..=most).contains(&count) {
            return Err(self.error("a function with too few or too many arguments"));
        }
        self.emit(Op::Builtin { builtin, count });
        Ok(())
    }

    /// An argument that is a regular expression, which is given or else on the stack.
    fn regexp_argument(&mut self) -> Result<Option<u32>, Error> {
        let start = self.code.len();
        self.expression()?;
        Ok(self.take_regexp(start))
    }

    fn comma(&mut self) -> Result<(), Error> {
        self.expect(&Token::Comma)?;
        self.skip_newlines()
    }

    fn find(&mut self) -> Result<(), Error> {
        self.expression()?;
        self.comma()?;
        let regexp = self.regexp_argument()?;
        self.expect(&Token::RightParenthesis)?;
        self.emit(Op::Find(regexp));
        Ok(())
    }

    fn split(&mut self) -> Result<(), Error> {
        self.expression()?;
        self.comma()?;
        let array = self.array()?;
        let mut by = SplitBy::Fields;
        if self.token != Token::RightParenthesis {
            self.comma()?;
            by = self.regexp_argument()?.map_or(SplitBy::Value, SplitBy::Regexp);
        }
        self.expect(&Token::RightParenthesis)?;
        self.emit(Op::Split(array, by));
        Ok(())
    }

    fn substitute(&mut self, is_global: bool) -> Result<(), Error> {
        let regexp = self.regexp_argument()?;
        self.comma()?;
        self.expression()?;
        let place = if self.token == Token::RightParenthesis {
            self.emit(Op::Number(0.0));
            Place::Field
        } else {
            self.comma()?;
            self.place()?
        };
        self.expect(&Token::RightParenthesis)?;
        self.emit(Op::Substitute { place, regexp, is_global });
        Ok(())
    }
}

/// What can be done only when all is read.
impl Parser<'_> {
    fn finish(mut self) -> Result<Program, Error> {
        for call in core::mem::take(&mut self.calls) {
            let function = &self.functions[call.function];
            let name = String::from_utf8_lossy(&function.name).into_owned();
            let Some((first, count)) = function.parameters else {
                return Err(Error::at(call.line, &format!("the function {name} isn't defined")));
            };
            if call.arguments.len() > count {
                return Err(Error::at(call.line, &format!("too many arguments for {name}")));
            }
            for (number, argument) in call.arguments.iter().enumerate() {
                match argument {
                    Some(argument) => self.link(*argument, first + number, call.line)?,
                    None => self.settle(first + number, false, call.line)?,
                }
            }
        }
        for function in &self.functions {
            if let Some(&number) = self.global_numbers.get(&function.name[..]) {
                let line = function.line.max(self.names[self.globals[number as usize]].line);
                let name = String::from_utf8_lossy(&function.name);
                return Err(Error::at(line, &format!("{name} is both a function and a variable")));
            }
        }
        let is_array: Vec<bool> = (0..self.names.len())
            .map(|name| self.names[self.root(name)].is_array == Some(true))
            .collect();
        let resolve = |code: &mut Code, first: usize| {
            for Instruction { op, .. } in code {
                let (Op::Argument(variable) | Op::LengthOf(variable)) = *op else { continue };
                let name = match variable {
                    Variable::Global(number) => self.globals[number as usize],
                    Variable::Local(number) => first + number as usize,
                };
                *op = match (*op, is_array[name]) {
                    (Op::Argument(_), false) => Op::Get(Place::Variable(variable)),
                    (Op::Argument(_), true) => Op::Array(variable),
                    (_, true) => Op::Elements(variable),
                    _ => continue,
                };
            }
        };
        let mut program = self.program;
        for code in [&mut program.begin, &mut program.rules, &mut program.end] {
            resolve(code, 0);
        }
        for mut function in self.functions {
            let (first, count) = function.parameters.unwrap_or_default();
            resolve(&mut function.code, first);
            let parameters = is_array[first..first + count].to_vec();
            program.functions.push(Function { code: function.code, parameters });
        }
        for name in self.globals {
            let is_array = is_array[name];
            let name = core::mem::take(&mut self.names[name].text);
            program.globals.push(Global { name, is_array });
        }
        Ok(program)
    }

    /// Have the names `one` and `other` be the same kind of thing.
    fn link(&mut self, one: usize, other: usize, line: u32) -> Result<(), Error> {
        let (one, other) = (self.root(one), self.root(other));
        if let Some(is_array) = self.names[one].is_array {
            self.settle(other, is_array, line)?;
        }
        if one != other {
            self.names[one].link = other;
        }
        Ok(())
    }
}
