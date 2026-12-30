//! The machine that runs the [`Step`]s.

use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use alloc::vec::Vec;

use crate::parse::{Function, Item, Name, Parser, Place, Step};
use crate::scan::{Comparison, Scanner};
use crate::{ERR_INTERRUPTED, Error, LIBRARY, LIBRARY_SCALE, Number};

/// How many calls can be in each other.
pub const CALLS_MAX: usize = 1000;

/// How many digits after the point `scale` can ask for.
pub const SCALE_MAX: u32 = 100_000;

/// The largest index and the largest base that is printed.
const INDEX_MAX: u32 = 65_535;
const OBASE_MAX: u32 = 1_000_000;

/// How many characters of a number stand on a line.
const LINE_LEN: usize = 70;

/// What a program has around it.
pub trait World {
    /// Put the next line of the program into `line`, without its newline, and say whether there
    /// was one.
    fn read_line(&mut self, line: &mut Vec<u8>) -> Result<bool, Error>;
    fn write(&mut self, bytes: &[u8]);
    /// Tell of `err` in the line `line`.
    fn report(&mut self, line: usize, err: Error);
    /// Whether what is being done should end.  It counts once, and is asked very often.
    fn is_interrupted(&mut self) -> bool;
}

type Array = BTreeMap<u32, Rc<Number>>;

#[derive(Clone)]
enum Value {
    Number(Rc<Number>),
    Array(Rc<Array>),
}

/// What a function was called from, and what it has put aside.
struct Frame {
    function: Rc<Function>,
    at: usize,
    /// How much was on the stack below the arguments.
    base: usize,
    saved: Vec<(Name, Value)>,
}

/// The variables, arrays and functions, and the machine's stack.
pub struct Calculator {
    /// Whether results at the top level are left out.
    pub is_silent: bool,
    variables: [Rc<Number>; 26],
    arrays: [Rc<Array>; 26],
    functions: [Option<Rc<Function>>; 26],
    last: Rc<Number>,
    ibase: u32,
    obase: u32,
    scale: u32,
    stack: Vec<Value>,
    frames: Vec<Frame>,
}

/// The library as a world, which has nothing but lines.
struct Shelf(core::str::Lines<'static>);

impl World for Shelf {
    fn read_line(&mut self, line: &mut Vec<u8>) -> Result<bool, Error> {
        let next = self.0.next();
        line.extend_from_slice(next.unwrap_or_default().as_bytes());
        Ok(next.is_some())
    }

    fn write(&mut self, _: &[u8]) {}

    fn report(&mut self, _: usize, _: Error) {}

    fn is_interrupted(&mut self) -> bool {
        false
    }
}

impl Default for Calculator {
    fn default() -> Calculator {
        let zero = Rc::new(Number::default());
        Calculator {
            is_silent: false,
            variables: core::array::from_fn(|_| zero.clone()),
            arrays: Default::default(),
            functions: Default::default(),
            last: zero,
            ibase: 10,
            obase: 10,
            scale: 0,
            stack: Vec::new(),
            frames: Vec::new(),
        }
    }
}

impl Calculator {
    /// Have the functions of the [`LIBRARY`], and its number of digits.
    pub fn load_library(&mut self) -> Result<(), Error> {
        let (mut scanner, mut shelf) = (Scanner::default(), Shelf(LIBRARY.lines()));
        loop {
            let mut parser = Parser::new(&mut scanner, &mut shelf);
            parser.is_decimal = true;
            match parser.item()? {
                Item::Function(letter, function) => {
                    self.functions[usize::from(letter)] = Some(Rc::new(function));
                }
                Item::Statement(_) => {}
                Item::Quit | Item::End => break,
            }
        }
        self.scale = LIBRARY_SCALE;
        Ok(())
    }

    /// Run the program that `world` gives, up to its end.  An error is reported, and the program
    /// goes on with the next line.  Return whether it goes on after the end, so without a `quit`.
    pub fn run(&mut self, world: &mut dyn World) -> bool {
        let mut scanner = Scanner::default();
        loop {
            let mut parser = Parser::new(&mut scanner, world);
            parser.is_silent = self.is_silent;
            let done = match parser.item() {
                Ok(Item::Statement(steps)) => self.statement(&steps, world),
                Ok(Item::Function(letter, function)) => {
                    self.functions[usize::from(letter)] = Some(Rc::new(function));
                    Ok(())
                }
                Ok(Item::Quit) => return false,
                Ok(Item::End) => return true,
                Err(err) => Err(err),
            };
            if let Err(err) = done {
                world.report(scanner.line_number(), err);
                scanner.skip_line();
            }
        }
    }

    /// Run a statement of the top level.  After an error all is as it was outside of the functions,
    /// but for what they gave to variables that aren't theirs.
    fn statement(&mut self, steps: &[Step], world: &mut dyn World) -> Result<(), Error> {
        let bases = (self.ibase, self.obase, self.scale);
        let mut at = 0;
        let done = loop {
            let running = self.frames.last_mut().map(|frame| {
                let at = frame.at;
                frame.at += 1;
                (frame.function.clone(), at)
            });
            let step = match &running {
                Some((function, at)) => function.steps.get(*at),
                None => {
                    at += 1;
                    steps.get(at - 1)
                }
            };
            let Some(step) = step else { break Ok(()) };
            match self.step(step, world) {
                Ok(None) => {}
                Ok(Some(to)) => match self.frames.last_mut() {
                    Some(frame) => frame.at = to,
                    None => at = to,
                },
                Err(err) => break Err(err),
            }
            if world.is_interrupted() {
                break Err(ERR_INTERRUPTED);
            }
        };
        if done.is_err() && !self.frames.is_empty() {
            while let Some(frame) = self.frames.pop() {
                self.restore(frame);
            }
            (self.ibase, self.obase, self.scale) = bases;
        }
        self.stack.clear();
        done
    }

    /// Do one step, and return where to go on if that isn't the next one.
    fn step(&mut self, step: &Step, world: &mut dyn World) -> Result<Option<usize>, Error> {
        let scale = self.scale as usize;
        let stop = &mut || world.is_interrupted();
        match step {
            Step::Number(number) => self.push(number.clone()),
            Step::Digits(digits) => self.push(Rc::new(Number::parse(digits, self.ibase, stop)?)),
            Step::Last => self.push(self.last.clone()),
            &Step::Load(place, keeps_index) => {
                let index = self.index(place)?;
                if keeps_index && matches!(place, Place::Element(_)) {
                    self.push(Rc::new(index.into()));
                }
                self.push(self.load(place, index));
            }
            &Step::Store(place) => {
                let number = self.pop();
                let index = self.index(place)?;
                self.store(place, index, number.clone())?;
                self.push(number);
            }
            &Step::Change(place, by, is_before) => {
                let index = self.index(place)?;
                let old = self.load(place, index);
                let one = Number::from(1);
                let new = Rc::new(if by < 0 { old.subtract(&one)? } else { old.add(&one)? });
                self.store(place, index, new.clone())?;
                self.push(if is_before { old } else { new });
            }
            Step::Operate(operator) => {
                let (b, a) = (self.pop(), self.pop());
                let result = match operator {
                    b'+' => a.add(&b),
                    b'-' => a.subtract(&b),
                    b'*' => a.multiply(&b, scale, stop),
                    b'/' => a.divide(&b, scale, stop),
                    b'%' => a.remainder(&b, scale, stop),
                    _ => a.power(&b, scale, stop),
                };
                self.push(Rc::new(result?));
            }
            Step::Negate => {
                let number = Rc::unwrap_or_clone(self.pop()).negate();
                self.push(Rc::new(number));
            }
            Step::Root => {
                let root = self.pop().root(scale, stop)?;
                self.push(Rc::new(root));
            }
            Step::Length => {
                let length = self.pop().length();
                self.push(Rc::new((length as u32).into()));
            }
            Step::ScaleOf => {
                let scale = self.pop().scale();
                self.push(Rc::new((scale as u32).into()));
            }
            Step::Array(letter) => {
                self.stack.push(Value::Array(self.arrays[usize::from(*letter)].clone()));
            }
            Step::Call(letter, count) => self.call(*letter, *count)?,
            Step::Return => {
                let result = self.pop();
                if let Some(frame) = self.frames.pop() {
                    self.stack.truncate(frame.base);
                    self.restore(frame);
                }
                self.push(result);
            }
            Step::Drop => _ = self.pop(),
            Step::Print => {
                self.last = self.pop();
                let text = self.last.text(self.obase, stop)?;
                print(&text, world)?;
            }
            Step::Text(text) => world.write(text),
            Step::Jump(to) => return Ok(Some(*to)),
            Step::JumpUnless(comparison, to) => {
                let (b, a) = (self.pop(), self.pop());
                let order = a.compare(&b)?;
                let holds = match comparison {
                    Comparison::Equal => order.is_eq(),
                    Comparison::Unequal => order.is_ne(),
                    Comparison::Less => order.is_lt(),
                    Comparison::LessOrEqual => order.is_le(),
                    Comparison::Greater => order.is_gt(),
                    Comparison::GreaterOrEqual => order.is_ge(),
                };
                return Ok(if holds { None } else { Some(*to) });
            }
        }
        Ok(None)
    }

    fn push(&mut self, number: Rc<Number>) {
        self.stack.push(Value::Number(number));
    }

    fn pop(&mut self) -> Rc<Number> {
        match self.stack.pop() {
            Some(Value::Number(number)) => number,
            _ => Rc::default(),
        }
    }

    /// Take the index of `place` from the stack, if it has one.
    fn index(&mut self, place: Place) -> Result<u32, Error> {
        let Place::Element(_) = place else { return Ok(0) };
        let index = self.pop().index().filter(|&index| index <= INDEX_MAX);
        index.ok_or("an index has to be from 0 to 65535")
    }

    fn load(&self, place: Place, index: u32) -> Rc<Number> {
        match place {
            Place::Variable(letter) => self.variables[usize::from(letter)].clone(),
            Place::Element(letter) => {
                self.arrays[usize::from(letter)].get(&index).cloned().unwrap_or_default()
            }
            Place::Ibase => Rc::new(self.ibase.into()),
            Place::Obase => Rc::new(self.obase.into()),
            Place::Scale => Rc::new(self.scale.into()),
        }
    }

    fn store(&mut self, place: Place, index: u32, number: Rc<Number>) -> Result<(), Error> {
        let within = |least, most, err| {
            number.index().filter(|number| (least..=most).contains(number)).ok_or(err)
        };
        match place {
            Place::Variable(letter) => self.variables[usize::from(letter)] = number,
            Place::Element(letter) => {
                Rc::make_mut(&mut self.arrays[usize::from(letter)]).insert(index, number);
            }
            Place::Ibase => self.ibase = within(2, 16, "ibase has to be from 2 to 16")?,
            Place::Obase => {
                self.obase = within(2, OBASE_MAX, "obase has to be from 2 to 1000000")?;
            }
            Place::Scale => {
                self.scale = within(0, SCALE_MAX, "scale has to be from 0 to 100000")?;
            }
        }
        Ok(())
    }

    fn call(&mut self, letter: u8, count: usize) -> Result<(), Error> {
        let function = self.functions[usize::from(letter)].clone().ok_or("no such function")?;
        let base = self.stack.len().saturating_sub(count);
        let is_array = |value: &Value| matches!(value, Value::Array(_));
        let names = function.arguments.iter().map(|&(_, is_array)| is_array);
        if !self.stack[base..].iter().map(is_array).eq(names) {
            return Err("other arguments than the function has");
        }
        if self.frames.len() == CALLS_MAX {
            return Err("too many calls in each other");
        }
        let given = self.stack.split_off(base);
        let mut saved = Vec::with_capacity(given.len() + function.locals.len());
        for (&name, value) in function.arguments.iter().zip(given) {
            saved.push((name, self.exchange(name, value)));
        }
        for &name in &function.locals {
            let (_, is_array) = name;
            let empty =
                if is_array { Value::Array(Rc::default()) } else { Value::Number(Rc::default()) };
            saved.push((name, self.exchange(name, empty)));
        }
        self.frames.push(Frame { function, at: 0, base, saved });
        Ok(())
    }

    /// Give `name` the value, and return the one that it had.
    fn exchange(&mut self, (letter, _): Name, value: Value) -> Value {
        let letter = usize::from(letter);
        match value {
            Value::Number(number) => {
                Value::Number(core::mem::replace(&mut self.variables[letter], number))
            }
            Value::Array(array) => {
                Value::Array(core::mem::replace(&mut self.arrays[letter], array))
            }
        }
    }

    fn restore(&mut self, frame: Frame) {
        for (name, value) in frame.saved.into_iter().rev() {
            self.exchange(name, value);
        }
    }
}

/// Print a number, on as many lines as it needs.
fn print(text: &str, world: &mut dyn World) -> Result<(), Error> {
    let mut lines = text.as_bytes().chunks(LINE_LEN).peekable();
    while let Some(line) = lines.next() {
        world.write(line);
        world.write(if lines.peek().is_some() { b"\\\n" } else { b"\n" });
        if lines.peek().is_some() && world.is_interrupted() {
            return Err(ERR_INTERRUPTED);
        }
    }
    Ok(())
}
