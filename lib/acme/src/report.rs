//! What goes between the process that has the editor and those that run commands: a [`Request`]
//! to run one, and each [`Report`] of what it does.
//!
//! Each of the two has a pipe of its own.  A report is written at once and is no longer than what a
//! pipe takes whole, so those of several commands don't mix.  It begins with [`HEAD`] bytes: a
//! letter for its kind, the number of the command, and the length of the rest.

use alloc::vec::Vec;

use edittext::NoMemory;

/// The most bytes of a report.
pub const REPORT_MAX: usize = 8192;

/// The bytes before what a report says.
const HEAD: usize = 7;

/// The most bytes of output in one report.
pub const OUTPUT_MAX: usize = REPORT_MAX - HEAD;

/// What a command did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Report<'a> {
    /// This process keeps it, and says the rest.
    Kept(u64),
    /// Its shell runs, and is this process, which leads its note group.
    Started(u64),
    /// It has been running for so long that the user is to see its name.
    Long,
    /// It wrote this to its standard output, or, unless that is wanted by itself, to its standard
    /// error.
    Output(&'a [u8]),
    /// It wrote this to its standard error, when its output is wanted by itself.
    Errors(&'a [u8]),
    /// Its shell has ended, with this status.  What it left behind may still write.
    Ended(&'a str),
    /// What it left behind holds its outputs, which are closed when this process ends.  That
    /// does nothing, and leads a note group.
    Held(u64),
    /// It could not be started.
    Failed(&'a str),
    /// Nothing more comes of it.
    Gone,
}

impl<'a> Report<'a> {
    /// Write the report, of the command `id`, to `to`, and return its bytes.  What is too long is
    /// cut.
    pub fn write<'b>(&self, id: u32, to: &'b mut [u8; REPORT_MAX]) -> &'b [u8] {
        let number;
        let (letter, rest): (u8, &[u8]) = match self {
            Report::Kept(pid) | Report::Started(pid) | Report::Held(pid) => {
                number = pid.to_le_bytes();
                let letter = match self {
                    Report::Kept(_) => b'k',
                    Report::Held(_) => b'h',
                    _ => b's',
                };
                (letter, &number)
            }
            Report::Long => (b'l', b""),
            Report::Output(bytes) => (b'o', bytes),
            Report::Errors(bytes) => (b'e', bytes),
            Report::Ended(status) => (b'x', status.as_bytes()),
            Report::Failed(why) => (b'f', why.as_bytes()),
            Report::Gone => (b'g', b""),
        };
        let len = rest.len().min(OUTPUT_MAX);
        to[0] = letter;
        to[1..5].copy_from_slice(&id.to_le_bytes());
        to[5..HEAD].copy_from_slice(&(len as u16).to_le_bytes());
        to[HEAD..HEAD + len].copy_from_slice(&rest[..len]);
        &to[..HEAD + len]
    }

    /// The number of the command that the report at the start of `bytes` is of, which need not be
    /// all there.
    pub fn command(bytes: &[u8]) -> Option<u32> {
        bytes.get(1..5)?.try_into().ok().map(u32::from_le_bytes)
    }

    /// The first report in `bytes` with the number of its command, and its length, or `None` when
    /// it isn't all there yet.  One of no known kind has only a length.
    pub fn parse(bytes: &'a [u8]) -> Option<(Option<(u32, Report<'a>)>, usize)> {
        let (head, rest) = bytes.split_first_chunk::<HEAD>()?;
        let [letter, a, b, c, d, low, high] = *head;
        let len = usize::from(u16::from_le_bytes([low, high]));
        let rest = rest.get(..len)?;
        let text = || core::str::from_utf8(rest).unwrap_or("not text");
        let number = || rest.try_into().ok().map(u64::from_le_bytes);
        let report = match letter {
            b'k' => number().map(Report::Kept),
            b's' => number().map(Report::Started),
            b'h' => number().map(Report::Held),
            b'l' => Some(Report::Long),
            b'o' => Some(Report::Output(rest)),
            b'e' => Some(Report::Errors(rest)),
            b'x' => Some(Report::Ended(text())),
            b'f' => Some(Report::Failed(text())),
            b'g' => Some(Report::Gone),
            _ => None,
        };
        let id = u32::from_le_bytes([a, b, c, d]);
        Some((report.map(|report| (id, report)), HEAD + len))
    }
}

/// The parts of a request that are not its input.
const PARTS: usize = 5;

/// The bytes of a request before its parts: its head, what the command is given and gives, and the
/// length of each part.
const PARTS_AT: usize = Request::HEAD + 2 + 4 * PARTS;

/// A command to run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Request<'a> {
    pub id: u32,
    /// The directory to run it in, which may not be there.
    pub dir: &'a str,
    /// The text for the shell.
    pub command: &'a str,
    /// The value of `$%`: the name of the window that the command was in.  It is empty, and the
    /// variable is not set, when that was in no window.
    pub file: &'a [u8],
    /// The value of `$winid`: the number of that window, or nothing in the same way.
    pub window: &'a [u8],
    /// The value of `$acmeaddr`: where the argument of a 2-1 chord is, or nothing.
    pub place: &'a [u8],
    /// Whether what it writes to its standard output is wanted by itself.
    pub is_collected: bool,
    /// What it reads, in two pieces, and `None` when that is nothing.
    pub input: Option<[&'a [u8]; 2]>,
}

impl<'a> Request<'a> {
    /// The bytes that say which command it is, and how many more come.
    pub const HEAD: usize = 12;

    /// The number of the command, and the bytes that come after the head.
    pub fn head(head: &[u8; Request::HEAD]) -> (u32, usize) {
        let [a, b, c, d, len @ ..] = *head;
        (u32::from_le_bytes([a, b, c, d]), u64::from_le_bytes(len) as usize)
    }

    /// The bytes of the request, with its head.
    pub fn bytes(&self) -> Result<Vec<u8>, NoMemory> {
        let parts =
            [self.dir.as_bytes(), self.command.as_bytes(), self.file, self.window, self.place];
        let input = self.input.unwrap_or_default();
        let len = PARTS_AT + parts.iter().chain(&input).map(|part| part.len()).sum::<usize>();
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len)?;
        bytes.extend_from_slice(&self.id.to_le_bytes());
        bytes.extend_from_slice(&((len - Request::HEAD) as u64).to_le_bytes());
        bytes.extend_from_slice(&[self.is_collected.into(), self.input.is_some().into()]);
        parts.iter().for_each(|part| bytes.extend_from_slice(&(part.len() as u32).to_le_bytes()));
        parts.iter().chain(&input).for_each(|part| bytes.extend_from_slice(part));
        Ok(bytes)
    }

    /// The request of the command `id` whose bytes after the head are `bytes`, or `None` when they
    /// are none.
    pub fn parse(id: u32, bytes: &'a [u8]) -> Option<Request<'a>> {
        let (&[is_collected, has_input], mut rest) = bytes.split_first_chunk()?;
        let mut lens = [0; PARTS];
        for len in &mut lens {
            let (bytes, after) = rest.split_first_chunk()?;
            (*len, rest) = (u32::from_le_bytes(*bytes) as usize, after);
        }
        let mut parts = [&rest[..0]; PARTS];
        for (part, len) in parts.iter_mut().zip(lens) {
            (*part, rest) = rest.split_at_checked(len)?;
        }
        let [dir, command, file, window, place] = parts;
        Some(Request {
            id,
            dir: core::str::from_utf8(dir).ok()?,
            command: core::str::from_utf8(command).ok()?,
            file,
            window,
            place,
            is_collected: is_collected != 0,
            input: (has_input != 0).then_some([rest, b""]),
        })
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use std::vec;

    /// However the bytes are cut, all reports come, in order and whole.
    #[test]
    fn reports_are_found_wherever_the_bytes_are_cut() {
        let wanted = [
            (1, Report::Kept(3)),
            (1, Report::Started(1 << 40)),
            (1, Report::Held(4)),
            (u32::MAX, Report::Output(b"a\0\xff")),
            (1, Report::Errors(b"")),
            (2, Report::Long),
            (2, Report::Ended("no matches")),
            (3, Report::Failed("no")),
            (2, Report::Gone),
        ];
        let mut bytes = vec![];
        for (id, report) in &wanted {
            bytes.extend_from_slice(report.write(*id, &mut [0; REPORT_MAX]));
        }
        for cut in 0..=bytes.len() {
            let (mut held, mut count) = (vec![], 0);
            for piece in [&bytes[..cut], &bytes[cut..]] {
                held.extend_from_slice(piece);
                while let Some((report, len)) = Report::parse(&held) {
                    assert_eq!(report, Some(wanted[count]), "{cut}");
                    count += 1;
                    held.drain(..len);
                }
            }
            assert_eq!((count, held.len()), (wanted.len(), 0), "{cut}");
        }
    }

    #[test]
    fn a_report_is_never_longer_than_a_pipe_takes() {
        let long = [b'x'; 2 * REPORT_MAX];
        let mut to = [0; REPORT_MAX];
        assert_eq!(Report::Output(&long).write(1, &mut to).len(), REPORT_MAX);
        for strange in [&b"?\x01\0\0\0\x02\0abc"[..], b"s\x01\0\0\0\x02\0abc"] {
            assert_eq!(Report::parse(strange), Some((None, 9)));
        }
    }

    #[test]
    fn a_request_is_read_as_it_was_written() {
        for input in [None, Some([&b""[..], b""]), Some([b"a\0", b"b"])] {
            let request = Request {
                id: 7,
                dir: "/d",
                command: "sort",
                file: b"/d/f",
                window: b"3",
                place: b"",
                is_collected: true,
                input,
            };
            let bytes = request.bytes().unwrap();
            let (head, rest) = bytes.split_first_chunk().unwrap();
            assert_eq!(Request::head(head), (7, rest.len()));
            let read = Request::parse(7, rest).unwrap();
            assert_eq!(read.input.map(|input| input.concat()), input.map(|input| input.concat()));
            assert_eq!(Request { input: None, ..read }, Request { input: None, ..request });
            let whole = rest.len() - input.map_or(0, |input| input.concat().len());
            assert!((0..whole).all(|len| Request::parse(7, &rest[..len]).is_none()));
        }
    }
}
