//! The user's terminal: the board's output and our own lines on one screen,
//! and raw mode for typing to the board.

use std::{
    fmt::Write as _,
    io::{self, IsTerminal, Write as _},
    mem, panic,
    process::{Command, Stdio},
    sync::Mutex,
};

/// Lays out console output and whole lines of our own as text for standard
/// output.  A line of our own always starts at the left edge, after a line
/// break if the board has left a line unfinished.
struct Screen {
    raw: bool,
    newline: &'static str,
    /// How many characters the unfinished line has.
    column: usize,
}

impl Screen {
    /// In raw mode the terminal does not return the cursor to the left edge
    /// at a newline, so every line ends with a carriage return too.
    fn new(raw: bool) -> Self {
        Self { raw, newline: if raw { "\r\n" } else { "\n" }, column: 0 }
    }

    /// Makes output from the board safe to print.  Newlines and tabs are
    /// kept, carriage returns are dropped, and every other byte that is not
    /// printable ASCII is shown as an escape such as `\x1b`, so the board
    /// cannot send the terminal control sequences.  In raw mode a backspace
    /// is kept too, as far as the start of the line.
    fn console(&mut self, bytes: &[u8]) -> String {
        let mut text = String::with_capacity(bytes.len());
        for &byte in bytes {
            match byte {
                b'\r' => {}
                b'\n' => {
                    text.push_str(self.newline);
                    self.column = 0;
                }
                b'\t' | b' '..=b'~' => {
                    text.push(byte.into());
                    self.column += 1;
                }
                0x08 if self.raw => {
                    if self.column > 0 {
                        text.push('\x08');
                        self.column -= 1;
                    }
                }
                _ => {
                    let start = text.len();
                    write!(text, "\\x{byte:02x}").unwrap();
                    self.column += text.len() - start;
                }
            }
        }
        text
    }

    /// One line of our own.
    fn line(&mut self, line: &str) -> String {
        format!("{}{line}{}", self.fresh_line(), self.newline)
    }

    /// Ends an unfinished line.
    fn fresh_line(&mut self) -> &'static str {
        if mem::take(&mut self.column) > 0 { self.newline } else { "" }
    }
}

/// Standard output, shared by the threads that print.  Each call prints
/// without interruption from the others.
pub struct Terminal(Mutex<Screen>);

impl Terminal {
    /// `raw` says whether the terminal is in raw mode.
    pub fn new(raw: bool) -> Self {
        Self(Mutex::new(Screen::new(raw)))
    }

    /// Prints output from the board.
    pub fn console(&self, bytes: &[u8]) {
        let mut screen = self.0.lock().unwrap();
        print!("{}", screen.console(bytes));
        let _ = io::stdout().flush();
    }

    /// Prints one line of our own.
    pub fn line(&self, line: &str) {
        let mut screen = self.0.lock().unwrap();
        print!("{}", screen.line(line));
    }

    /// Ends an unfinished line.
    pub fn fresh_line(&self) {
        let mut screen = self.0.lock().unwrap();
        print!("{}", screen.fresh_line());
    }
}

/// The key that leaves the console, Ctrl-].
const EXIT_KEY: u8 = 0x1d;

/// Splits typed bytes into those to send to the board, which are unchanged,
/// and whether the exit key was among them.  The exit key and anything after
/// it is not sent.
pub fn typed(bytes: &[u8]) -> (&[u8], bool) {
    match bytes.iter().position(|&b| b == EXIT_KEY) {
        Some(end) => (&bytes[..end], true),
        None => (bytes, false),
    }
}

/// Fails unless standard input is a terminal.
pub fn check_input() -> Result<(), String> {
    if io::stdin().is_terminal() {
        Ok(())
    } else {
        Err("--console needs a terminal on standard input".into())
    }
}

/// Keeps the terminal on standard input in raw mode until dropped.
///
/// A panic restores it too, through a panic hook, because a build may abort
/// on a panic without dropping anything.
pub struct RawMode {
    saved: String,
}

impl RawMode {
    pub fn enter() -> Result<Self, String> {
        check_input()?;
        let saved = stty(&["-g"])?.trim().to_owned();
        let guard = Self { saved: saved.clone() };
        let hook = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            let _ = stty(&[&saved]);
            hook(info);
        }));
        stty(&["raw", "-echo"])?;
        Ok(guard)
    }
}

impl Drop for RawMode {
    fn drop(&mut self) {
        if let Err(e) = stty(&[&self.saved]) {
            eprintln!("cannot restore the terminal, run `stty sane`: {e}");
        }
    }
}

/// Runs `stty` on the terminal on standard input, and returns its output.
fn stty(args: &[&str]) -> Result<String, String> {
    let output = Command::new("stty")
        .args(args)
        .stdin(Stdio::inherit())
        .output()
        .map_err(|e| format!("stty: {e}"))?;
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    } else {
        Err(String::from_utf8_lossy(&output.stderr).trim().to_owned())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn console_output_is_escaped() {
        let mut screen = Screen::new(false);
        assert_eq!(screen.console(b"a\tb\r\n~ "), "a\tb\n~ ");
        assert_eq!(screen.console(b"\x1b[2J\x07\x08\0\x7f"), "\\x1b[2J\\x07\\x08\\x00\\x7f");
        assert_eq!(screen.console(b"\x9b\xc3\xa9"), "\\x9b\\xc3\\xa9");
        for byte in 0..=u8::MAX {
            let text = screen.console(&[byte]);
            assert!(text.bytes().all(|b| matches!(b, b'\n' | b'\t' | b' '..=b'~')));
        }
    }

    #[test]
    fn our_lines_start_at_the_left_edge() {
        let mut screen = Screen::new(false);
        assert_eq!(screen.line("one"), "one\n");
        assert_eq!(screen.console(b"boo"), "boo");
        assert_eq!(screen.line("two"), "\ntwo\n");
        assert_eq!(screen.line("three"), "three\n");
        assert_eq!(screen.console(b"t\r\n"), "t\n");
        assert_eq!(screen.line("four"), "four\n");
        assert_eq!(screen.console(b"x\r"), "x");
        assert_eq!(screen.console(b""), "");
        assert_eq!(screen.fresh_line(), "\n");
        assert_eq!(screen.fresh_line(), "");
    }

    #[test]
    fn raw_mode_lines_return_the_cursor() {
        let mut screen = Screen::new(true);
        assert_eq!(screen.console(b"a\r\nb\nc\x1b\r"), "a\r\nb\r\nc\\x1b");
        assert_eq!(screen.line("ours"), "\r\nours\r\n");
        assert_eq!(screen.line("ours"), "ours\r\n");
        assert_eq!(screen.fresh_line(), "");
    }

    #[test]
    fn a_backspace_stays_inside_the_line() {
        let mut screen = Screen::new(true);
        assert_eq!(screen.console(b"% ab\x08 \x08"), "% ab\x08 \x08");
        assert_eq!(screen.console(b"c\r\n\x08"), "c\r\n");
        assert_eq!(screen.console(b"a\x08\x08\x08b"), "a\x08b");
        assert_eq!(screen.console(b"\n\x1b\x08\x08\x08\x08\x08"), "\r\n\\x1b\x08\x08\x08\x08");
        assert_eq!(screen.line("ours"), "ours\r\n");
    }

    #[test]
    fn typed_bytes_are_sent_up_to_the_exit_key() {
        assert_eq!(typed(b"ping\r"), (&b"ping\r"[..], false));
        assert_eq!(
            typed(b"\x03\x04\x1a\x1b[A\x7f\0\xff"),
            (&b"\x03\x04\x1a\x1b[A\x7f\0\xff"[..], false)
        );
        assert_eq!(typed(b"ab\x1dcd\x1d"), (&b"ab"[..], true));
        assert_eq!(typed(b"\x1d"), (&b""[..], true));
        assert_eq!(typed(b""), (&b""[..], false));
    }
}
