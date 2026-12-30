//! Statements and functions, made into [`Step`]s.

use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use crate::run::World;
use crate::scan::{Comparison, Scanner, Token, Word};
use crate::{Error, Number};

/// How deep brackets and statements can be in each other.
const NESTED_MAX: usize = 100;

const ERR_SYNTAX: Error = "syntax error";
const ERR_NESTED: Error = "too many brackets or statements in each other";
const ERR_ENDED: Error = "unexpected end of the file";

/// What a number is kept in.  An element's index is on the stack.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Variable(u8),
    Element(u8),
    Ibase,
    Obase,
    Scale,
}

/// One step of a program.  Most take their numbers from the stack and put the result there.
#[derive(Debug)]
pub enum Step {
    /// A number that means the same in every `ibase`.
    Number(Rc<Number>),
    /// A number as it is written.
    Digits(String),
    /// The number that was printed last.
    Last,
    /// Get what is in the place.  The index stays, below it, if that is asked for.
    Load(Place, bool),
    /// Put the topmost number into the place, and leave it on the stack.
    Store(Place),
    /// Add the number to what is in the place, and leave what it is then, or was before.
    Change(Place, i8, bool),
    Operate(u8),
    Negate,
    Root,
    Length,
    ScaleOf,
    /// The array itself, as an argument.
    Array(u8),
    /// Call the function with that many arguments.
    Call(u8, usize),
    Return,
    Drop,
    Print,
    Text(String),
    Jump(usize),
    /// Compare the two topmost numbers, and go there unless it holds.
    JumpUnless(Comparison, usize),
}

/// A name in a list of arguments or of `auto` ones, and whether it is an array.
pub type Name = (u8, bool);

#[derive(Debug)]
pub struct Function {
    pub arguments: Vec<Name>,
    pub locals: Vec<Name>,
    pub steps: Vec<Step>,
}

/// What stands at the top level.
pub enum Item {
    Statement(Vec<Step>),
    Function(u8, Function),
    Quit,
    End,
}

/// Why there is no item.
pub enum Stop {
    Quit,
    Fault(Error),
}

impl From<Error> for Stop {
    fn from(err: Error) -> Stop {
        Stop::Fault(err)
    }
}

type Parsed<T> = Result<T, Stop>;

pub struct Parser<'a> {
    pub scanner: &'a mut Scanner,
    pub world: &'a mut dyn World,
    /// Whether the numbers are decimal, whatever `ibase` is.
    pub is_decimal: bool,
    /// Whether results at the top level are left out.
    pub is_silent: bool,
    steps: Vec<Step>,
    /// For each loop around, the jumps to its end.
    loops: Vec<Vec<usize>>,
    is_function: bool,
    depth: usize,
}

impl<'a> Parser<'a> {
    pub fn new(scanner: &'a mut Scanner, world: &'a mut dyn World) -> Parser<'a> {
        Parser {
            scanner,
            world,
            is_decimal: false,
            is_silent: false,
            steps: Vec::new(),
            loops: Vec::new(),
            is_function: false,
            depth: 0,
        }
    }

    /// The next statement or function, with no more read than its last line.
    pub fn item(mut self) -> Result<Item, Error> {
        match self.whole_item() {
            Ok(item) => Ok(item),
            Err(Stop::Quit) => Ok(Item::Quit),
            Err(Stop::Fault(err)) => Err(err),
        }
    }

    fn whole_item(&mut self) -> Parsed<Item> {
        while matches!(self.peek()?, Token::Newline | Token::Mark(b';')) {
            self.next()?;
        }
        if *self.peek()? == Token::End {
            return Ok(Item::End);
        }
        let item = if *self.peek()? == Token::Word(Word::Define) {
            self.next()?;
            self.function()?
        } else {
            self.statement(true)?;
            Item::Statement(core::mem::take(&mut self.steps))
        };
        match self.peek()? {
            Token::Newline | Token::Mark(b';') => _ = self.next()?,
            Token::End => {}
            _ => return Err(ERR_SYNTAX.into()),
        }
        Ok(item)
    }

    fn peek(&mut self) -> Parsed<&Token> {
        Ok(self.scanner.peek(self.world)?)
    }

    /// The next token.  `quit` counts here already, wherever it stands.
    fn next(&mut self) -> Parsed<Token> {
        match self.scanner.next(self.world)? {
            Token::Word(Word::Quit) => Err(Stop::Quit),
            token => Ok(token),
        }
    }

    fn takes(&mut self, token: &Token) -> Parsed<bool> {
        let is_there = self.peek()? == token;
        if is_there {
            self.next()?;
        }
        Ok(is_there)
    }

    fn expect(&mut self, mark: u8) -> Parsed<()> {
        match self.next()? {
            Token::Mark(found) if found == mark => Ok(()),
            Token::End => Err(ERR_ENDED.into()),
            _ => Err(ERR_SYNTAX.into()),
        }
    }

    fn skip_newlines(&mut self) -> Parsed<()> {
        while self.takes(&Token::Newline)? {}
        Ok(())
    }

    /// Do `parse` one level deeper.
    fn nest<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.depth == NESTED_MAX {
            return Err(ERR_NESTED.into());
        }
        self.depth += 1;
        let parsed = parse(self);
        self.depth -= 1;
        parsed
    }

    /// What follows `define`.
    fn function(&mut self) -> Parsed<Item> {
        let Token::Letter(letter) = self.next()? else { return Err(ERR_SYNTAX.into()) };
        self.expect(b'(')?;
        let mut arguments = Vec::new();
        if !self.takes(&Token::Mark(b')'))? {
            self.names(&mut arguments)?;
            self.expect(b')')?;
        }
        self.skip_newlines()?;
        self.expect(b'{')?;
        self.is_function = true;
        let mut locals = Vec::new();
        loop {
            while matches!(self.peek()?, Token::Newline | Token::Mark(b';')) {
                self.next()?;
            }
            if !self.takes(&Token::Word(Word::Auto))? {
                break;
            }
            self.names(&mut locals)?;
        }
        let names = arguments.iter().chain(&locals);
        if names.clone().enumerate().any(|(at, name)| names.clone().skip(at + 1).any(|b| b == name))
        {
            return Err("a name is there twice".into());
        }
        self.block()?;
        self.push_number(0);
        self.steps.push(Step::Return);
        let steps = core::mem::take(&mut self.steps);
        Ok(Item::Function(letter, Function { arguments, locals, steps }))
    }

    fn names(&mut self, names: &mut Vec<Name>) -> Parsed<()> {
        loop {
            names.push(match self.next()? {
                Token::Letter(letter) => (letter, false),
                Token::Array(letter) => (letter, true),
                _ => return Err(ERR_SYNTAX.into()),
            });
            if !self.takes(&Token::Mark(b','))? {
                return Ok(());
            }
        }
    }

    /// The statements up to the `}`.
    fn block(&mut self) -> Parsed<()> {
        loop {
            while matches!(self.peek()?, Token::Newline | Token::Mark(b';')) {
                self.next()?;
            }
            if self.takes(&Token::Mark(b'}'))? {
                return Ok(());
            }
            self.statement(false)?;
            match self.peek()? {
                Token::Newline | Token::Mark(b';' | b'}') => {}
                Token::End => return Err(ERR_ENDED.into()),
                _ => return Err(ERR_SYNTAX.into()),
            }
        }
    }

    fn statement(&mut self, is_top: bool) -> Parsed<()> {
        self.nest(|parser| parser.any_statement(is_top))
    }

    fn any_statement(&mut self, is_top: bool) -> Parsed<()> {
        let word = match self.peek()? {
            Token::Mark(b';' | b'}') | Token::Newline | Token::End => return Ok(()),
            Token::Mark(b'{') => {
                self.next()?;
                return self.block();
            }
            Token::Text(_) => {
                if let Token::Text(text) = self.next()? {
                    self.steps.push(Step::Text(text));
                }
                return Ok(());
            }
            Token::Word(word) => *word,
            _ => return self.expression_statement(is_top),
        };
        match word {
            Word::Print => {
                self.next()?;
                self.expression()?;
                self.steps.push(Step::Print);
            }
            Word::Return => {
                self.next()?;
                if !self.is_function {
                    return Err("return outside of a function".into());
                }
                match self.peek()? {
                    Token::Mark(b';' | b'}') | Token::Newline => self.push_number(0),
                    _ => _ = self.expression()?,
                }
                self.steps.push(Step::Return);
            }
            Word::Break => {
                self.next()?;
                let jumps = self.loops.last_mut().ok_or("break outside of a loop")?;
                jumps.push(self.steps.len());
                self.steps.push(Step::Jump(0));
            }
            Word::If => {
                self.next()?;
                self.expect(b'(')?;
                let jump = self.condition()?;
                self.expect(b')')?;
                self.body()?;
                self.aim(jump);
            }
            Word::While => {
                self.next()?;
                self.expect(b'(')?;
                let start = self.steps.len();
                let jump = self.condition()?;
                self.expect(b')')?;
                self.loops.push(Vec::from([jump]));
                self.body()?;
                self.steps.push(Step::Jump(start));
                self.end_loop();
            }
            Word::For => self.for_statement()?,
            Word::Define => return Err("a function in a statement".into()),
            Word::Auto => return Err("auto has to be the first in a function".into()),
            Word::Quit => return Err(Stop::Quit),
            Word::Ibase | Word::Obase | Word::Scale | Word::Length | Word::Sqrt => {
                self.expression_statement(is_top)?;
            }
        }
        Ok(())
    }

    fn for_statement(&mut self) -> Parsed<()> {
        self.next()?;
        self.expect(b'(')?;
        self.expression()?;
        self.steps.push(Step::Drop);
        self.expect(b';')?;
        let start = self.steps.len();
        let jump = self.condition()?;
        self.expect(b';')?;
        let to_body = self.steps.len();
        self.steps.push(Step::Jump(0));
        self.expression()?;
        self.steps.push(Step::Drop);
        self.steps.push(Step::Jump(start));
        self.expect(b')')?;
        self.aim(to_body);
        self.loops.push(Vec::from([jump]));
        self.body()?;
        self.steps.push(Step::Jump(to_body + 1));
        self.end_loop();
        Ok(())
    }

    /// The statement that belongs to a condition.  It can stand on the next line.
    fn body(&mut self) -> Parsed<()> {
        self.skip_newlines()?;
        if *self.peek()? == Token::End {
            return Err(ERR_ENDED.into());
        }
        self.statement(false)
    }

    fn end_loop(&mut self) {
        for jump in self.loops.pop().unwrap_or_default() {
            self.aim(jump);
        }
    }

    /// Have the jump at `at` go to what comes next.
    fn aim(&mut self, at: usize) {
        let end = self.steps.len();
        if let Step::Jump(to) | Step::JumpUnless(_, to) = &mut self.steps[at] {
            *to = end;
        }
    }

    fn expression_statement(&mut self, is_top: bool) -> Parsed<()> {
        let is_assignment = self.expression()?;
        let is_printed = is_top && !is_assignment && !self.is_silent;
        self.steps.push(if is_printed { Step::Print } else { Step::Drop });
        Ok(())
    }

    /// A comparison, or an expression that isn't 0.  Return where the jump is for when it doesn't
    /// hold.
    fn condition(&mut self) -> Parsed<usize> {
        self.expression()?;
        let comparison = if let Token::Compare(comparison) = *self.peek()? {
            self.next()?;
            self.expression()?;
            comparison
        } else {
            self.push_number(0);
            Comparison::Unequal
        };
        self.steps.push(Step::JumpUnless(comparison, 0));
        Ok(self.steps.len() - 1)
    }

    fn push_number(&mut self, number: u32) {
        self.steps.push(Step::Number(Rc::new(number.into())));
    }

    /// Any expression.  Return whether all of it is an assignment.
    fn expression(&mut self) -> Parsed<bool> {
        self.nest(|parser| parser.binary(0))
    }

    /// Operators that bind as `level` says or more tightly.
    fn binary(&mut self, level: usize) -> Parsed<bool> {
        const LEVELS: [&[u8]; 2] = [b"+-", b"*/%"];
        let Some(operators) = LEVELS.get(level) else { return self.power() };
        let mut is_assignment = self.binary(level + 1)?;
        while let Token::Operator(operator) = *self.peek()?
            && operators.contains(&operator)
        {
            self.next()?;
            self.binary(level + 1)?;
            self.steps.push(Step::Operate(operator));
            is_assignment = false;
        }
        Ok(is_assignment)
    }

    /// A power, or one with a `-` in front.
    fn power(&mut self) -> Parsed<bool> {
        if self.takes(&Token::Operator(b'-'))? {
            self.nest(Parser::power)?;
            self.steps.push(Step::Negate);
            return Ok(false);
        }
        let is_assignment = self.primary()?;
        if !self.takes(&Token::Operator(b'^'))? {
            return Ok(is_assignment);
        }
        self.nest(Parser::power)?;
        self.steps.push(Step::Operate(b'^'));
        Ok(false)
    }

    fn primary(&mut self) -> Parsed<bool> {
        match self.next()? {
            Token::Number(digits) if self.is_decimal => {
                self.steps.push(Step::Number(Rc::new(Number::parse(&digits, 10)?)));
            }
            Token::Number(digits) => self.steps.push(Step::Digits(digits)),
            Token::Point => self.steps.push(Step::Last),
            Token::Mark(b'(') => {
                self.expression()?;
                self.expect(b')')?;
            }
            token @ (Token::Increment | Token::Decrement) => {
                let next = self.next()?;
                let place = self.place(next)?.ok_or(ERR_SYNTAX)?;
                self.steps.push(Step::Change(place, sign(&token), false));
            }
            Token::Word(Word::Sqrt) => self.bracketed(Step::Root)?,
            Token::Word(Word::Length) => self.bracketed(Step::Length)?,
            Token::Word(Word::Scale) if *self.peek()? == Token::Mark(b'(') => {
                self.bracketed(Step::ScaleOf)?;
            }
            Token::Letter(letter) if *self.peek()? == Token::Mark(b'(') => self.call(letter)?,
            Token::End => return Err(ERR_ENDED.into()),
            token => {
                let place = self.place(token)?.ok_or(ERR_SYNTAX)?;
                return self.use_of(place);
            }
        }
        Ok(false)
    }

    fn bracketed(&mut self, step: Step) -> Parsed<()> {
        self.expect(b'(')?;
        self.expression()?;
        self.expect(b')')?;
        self.steps.push(step);
        Ok(())
    }

    /// The place that `token` names, with the steps for its index.
    fn place(&mut self, token: Token) -> Parsed<Option<Place>> {
        Ok(Some(match token {
            Token::Letter(letter) if self.takes(&Token::Mark(b'['))? => {
                self.expression()?;
                self.expect(b']')?;
                Place::Element(letter)
            }
            Token::Letter(letter) => Place::Variable(letter),
            Token::Word(Word::Ibase) => Place::Ibase,
            Token::Word(Word::Obase) => Place::Obase,
            Token::Word(Word::Scale) => Place::Scale,
            _ => return Ok(None),
        }))
    }

    /// What is done with `place`.  Return whether it is an assignment.
    fn use_of(&mut self, place: Place) -> Parsed<bool> {
        match *self.peek()? {
            Token::Assign(operator) => {
                self.next()?;
                if operator != b'=' {
                    self.steps.push(Step::Load(place, true));
                }
                self.expression()?;
                if operator != b'=' {
                    self.steps.push(Step::Operate(operator));
                }
                self.steps.push(Step::Store(place));
                return Ok(true);
            }
            ref token @ (Token::Increment | Token::Decrement) => {
                let by = sign(token);
                self.next()?;
                self.steps.push(Step::Change(place, by, true));
            }
            _ => self.steps.push(Step::Load(place, false)),
        }
        Ok(false)
    }

    fn call(&mut self, letter: u8) -> Parsed<()> {
        self.next()?;
        let mut count = 0;
        if !self.takes(&Token::Mark(b')'))? {
            loop {
                if let Token::Array(letter) = *self.peek()? {
                    self.next()?;
                    self.steps.push(Step::Array(letter));
                } else {
                    self.expression()?;
                }
                count += 1;
                if !self.takes(&Token::Mark(b','))? {
                    break;
                }
            }
            self.expect(b')')?;
        }
        self.steps.push(Step::Call(letter, count));
        Ok(())
    }
}

fn sign(token: &Token) -> i8 {
    if *token == Token::Decrement { -1 } else { 1 }
}
