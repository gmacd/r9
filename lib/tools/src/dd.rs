//! `dd`: a copy by blocks, with conversions.

use alloc::vec::Vec;
use core::fmt;

use command::{ERR_NOMEM, Error};

/// The size of a block when none is given.
const BLOCK: usize = 512;

/// What is wrong with the command line: the argument, and why.
#[derive(Debug, PartialEq, Eq)]
pub struct Fault<'a>(pub &'a str, pub &'static str);

/// What is done with lines and blocks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Records {
    Kept,
    /// Lines become blocks.
    Block,
    /// Blocks become lines.
    Unblock,
}

/// What the command line asks for.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Options<'a> {
    pub input: Option<&'a str>,
    pub output: Option<&'a str>,
    pub input_block: usize,
    pub output_block: usize,
    /// The blocks of the input that are read and dropped.
    pub skip: u64,
    /// The bytes that are passed over by a seek.
    pub input_start: i64,
    /// Where in the output the copy starts.
    pub output_start: i64,
    /// How many times the input ends.
    pub files: u64,
    /// The most blocks that are copied.
    pub count: Option<u64>,
    pub is_truncating: bool,
    pub is_quiet: bool,
    /// Whether the copy goes on after a read that failed.
    pub is_tolerant: bool,
    /// Whether each block is written as it was read.
    is_whole: bool,
    records: Records,
    record: usize,
    is_lower: bool,
    is_upper: bool,
    is_swapping: bool,
    is_filling: bool,
}

impl<'a> Options<'a> {
    /// The options of the command line `args`.
    pub fn parse(mut args: impl Iterator<Item = &'a str>) -> Result<Options<'a>, Fault<'a>> {
        let mut options = Options {
            input: None,
            output: None,
            input_block: BLOCK,
            output_block: BLOCK,
            skip: 0,
            input_start: 0,
            output_start: 0,
            files: 1,
            count: None,
            is_truncating: true,
            is_quiet: false,
            is_tolerant: false,
            is_whole: false,
            records: Records::Kept,
            record: 0,
            is_lower: false,
            is_upper: false,
            is_swapping: false,
            is_filling: false,
        };
        let (mut block, mut input_blocks, mut output_blocks) = (None, 0, 0);
        while let Some(arg) = args.next() {
            let name = arg.strip_prefix('-').ok_or(Fault(arg, "not an option"))?;
            let is_known = matches!(
                name,
                "if" | "of"
                    | "ibs"
                    | "obs"
                    | "bs"
                    | "cbs"
                    | "skip"
                    | "iseek"
                    | "iseekb"
                    | "oseek"
                    | "oseekb"
                    | "files"
                    | "count"
                    | "trunc"
                    | "quiet"
                    | "conv"
            );
            if !is_known {
                return Err(Fault(arg, "not an option"));
            }
            let value = args.next().ok_or(Fault(arg, "missing value"))?;
            match name {
                "if" => options.input = Some(value),
                "of" => options.output = Some(value),
                "conv" => options.convert(value)?,
                _ => {
                    let wrong = Fault(value, "bad number");
                    let Some(number) = number(value) else { return Err(wrong) };
                    let size = usize::try_from(number).map_err(|_| Fault(value, "bad number"))?;
                    match name {
                        "ibs" => options.input_block = size,
                        "obs" => options.output_block = size,
                        "bs" => block = Some(size),
                        "cbs" => options.record = size,
                        "skip" => options.skip = number,
                        "iseek" => input_blocks = number,
                        "iseekb" => options.input_start = place(number, 1, value)?,
                        "oseek" => output_blocks = number,
                        "oseekb" => options.output_start = place(number, 1, value)?,
                        "files" => options.files = number,
                        "count" => options.count = Some(number),
                        "trunc" => options.is_truncating = number != 0,
                        _ => options.is_quiet = number != 0,
                    }
                }
            }
        }
        if let Some(size) = block {
            (options.input_block, options.output_block) = (size, size);
        }
        if options.input_block == 0 || options.output_block == 0 {
            return Err(Fault("0", "bad block size"));
        }
        if options.record == 0 {
            options.records = Records::Kept;
        }
        let is_converted = options.is_lower || options.is_upper || options.is_swapping;
        options.is_whole = block.is_some() && options.records == Records::Kept && !is_converted;
        if input_blocks > 0 {
            options.input_start = place(input_blocks, options.input_block, "-iseek")?;
        }
        if output_blocks > 0 {
            options.output_start = place(output_blocks, options.output_block, "-oseek")?;
        }
        Ok(options)
    }

    fn convert(&mut self, list: &'a str) -> Result<(), Fault<'a>> {
        for name in list.split(',').filter(|name| !name.is_empty()) {
            match name {
                "block" => self.records = Records::Block,
                "unblock" => self.records = Records::Unblock,
                "lcase" => self.is_lower = true,
                "ucase" => self.is_upper = true,
                "swab" => self.is_swapping = true,
                "noerror" => self.is_tolerant = true,
                "sync" => self.is_filling = true,
                "ascii" | "ebcdic" | "ibm" => return Err(Fault(name, "no EBCDIC here")),
                _ => return Err(Fault(name, "not a conversion")),
            }
        }
        Ok(())
    }
}

/// The offset of `number` blocks.
fn place<'a>(number: u64, block: usize, what: &'a str) -> Result<i64, Fault<'a>> {
    let offset = number.checked_mul(block as u64).and_then(|offset| i64::try_from(offset).ok());
    offset.ok_or(Fault(what, "bad number"))
}

/// The number that `text` is: factors with an `x` between them, each with any of `k`, `b` and `m`
/// after it.
fn number(text: &str) -> Option<u64> {
    text.split('x').try_fold(1, |product: u64, factor| {
        let digits = factor.trim_end_matches(['k', 'b', 'm']);
        let is_number = !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit());
        let number = digits.parse().ok().filter(|_| is_number)?;
        let units = factor[digits.len()..].bytes().try_fold(product, |product, unit| {
            product.checked_mul(match unit {
                b'k' => 1024,
                b'b' => 512,
                _ => 1024 * 1024,
            })
        })?;
        units.checked_mul(number)
    })
}

/// How many blocks there were, which prints as `2+1`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Blocks {
    pub full: u64,
    pub partial: u64,
}

impl Blocks {
    fn add(&mut self, is_full: bool) {
        if is_full {
            self.full += 1;
        } else {
            self.partial += 1;
        }
    }
}

impl fmt::Display for Blocks {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}+{}", self.full, self.partial)
    }
}

/// Makes the blocks of the output from those of the input.
pub struct Converter<'a> {
    options: &'a Options<'a>,
    /// The output that is no whole block yet.
    out: Vec<u8>,
    /// The bytes of the line or block in hand.
    column: usize,
    /// The blanks not written yet, as they may be the last ones of a block.
    blanks: usize,
    pub read: Blocks,
    pub written: Blocks,
    /// The lines that were longer than a block.
    pub truncated: u64,
}

impl<'a> Converter<'a> {
    pub fn new(options: &'a Options<'a>) -> Result<Converter<'a>, Error> {
        let mut out = Vec::new();
        let len = if options.is_whole { 0 } else { options.output_block };
        out.try_reserve_exact(len).map_err(|_| ERR_NOMEM)?;
        Ok(Converter {
            options,
            out,
            column: 0,
            blanks: 0,
            read: Blocks::default(),
            written: Blocks::default(),
            truncated: 0,
        })
    }

    /// Convert the first `len` bytes of `block`, which has the length of an input block, and give
    /// `write` each block of output that is full.
    pub fn push(
        &mut self,
        block: &mut [u8],
        mut len: usize,
        write: &mut dyn FnMut(&[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        self.read.add(len == block.len());
        if self.options.is_filling {
            block[len..].fill(0);
            len = block.len();
        }
        let block = &mut block[..len];
        if self.options.is_swapping {
            block.as_chunks_mut::<2>().0.iter_mut().for_each(|pair| pair.reverse());
        }
        if self.options.is_upper {
            block.make_ascii_uppercase();
        }
        if self.options.is_lower {
            block.make_ascii_lowercase();
        }
        if self.options.is_whole {
            return if len == 0 { Ok(()) } else { self.write(block, write) };
        }
        match self.options.records {
            Records::Kept => self.keep(block, write),
            Records::Block => block.iter().try_for_each(|&byte| self.block(byte, write)),
            Records::Unblock => block.iter().try_for_each(|&byte| self.unblock(byte, write)),
        }
    }

    /// Finish the last line or block, and write what is left.
    pub fn finish(
        &mut self,
        write: &mut dyn FnMut(&[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        match self.options.records {
            Records::Block if self.column > 0 => self.block(b'\n', write)?,
            Records::Unblock if self.column > 0 => self.end_line(write)?,
            _ => {}
        }
        self.write_out(write)
    }

    fn write(
        &mut self,
        block: &[u8],
        write: &mut dyn FnMut(&[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        write(block)?;
        self.written.add(block.len() == self.options.output_block);
        Ok(())
    }

    fn write_out(
        &mut self,
        write: &mut dyn FnMut(&[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let mut out = core::mem::take(&mut self.out);
        let result = if out.is_empty() { Ok(()) } else { self.write(&out, write) };
        out.clear();
        self.out = out;
        result
    }

    fn keep(
        &mut self,
        mut bytes: &[u8],
        write: &mut dyn FnMut(&[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        while !bytes.is_empty() {
            let room = self.options.output_block - self.out.len();
            let (now, later) = bytes.split_at(room.min(bytes.len()));
            self.out.extend_from_slice(now);
            bytes = later;
            if self.out.len() == self.options.output_block {
                self.write_out(write)?;
            }
        }
        Ok(())
    }

    fn block(
        &mut self,
        byte: u8,
        write: &mut dyn FnMut(&[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let record = self.options.record;
        if byte == b'\n' {
            for _ in self.column..record {
                self.keep(b" ", write)?;
            }
            self.column = 0;
            return Ok(());
        }
        self.truncated += u64::from(self.column == record);
        self.column += 1;
        if self.column <= record { self.keep(&[byte], write) } else { Ok(()) }
    }

    fn unblock(
        &mut self,
        byte: u8,
        write: &mut dyn FnMut(&[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        if byte == b' ' {
            self.blanks += 1;
        } else {
            for _ in 0..core::mem::take(&mut self.blanks) {
                self.keep(b" ", write)?;
            }
            self.keep(&[byte], write)?;
        }
        self.column += 1;
        if self.column == self.options.record { self.end_line(write) } else { Ok(()) }
    }

    fn end_line(&mut self, write: &mut dyn FnMut(&[u8]) -> Result<(), Error>) -> Result<(), Error> {
        self.column = 0;
        self.blanks = 0;
        self.keep(b"\n", write)
    }
}
