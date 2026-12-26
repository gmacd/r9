//! The user's terminal: the board's output and our own lines, on one screen.

use std::{
    fmt::Write as _,
    io::{self, Write as _},
    mem,
    sync::Mutex,
};

/// Lays out console output and whole lines of our own as text for standard
/// output.  A line of our own always starts at the left edge, after a line
/// break if the board has left a line unfinished.
#[derive(Default)]
struct Screen {
    mid_line: bool,
}

impl Screen {
    /// Makes output from the board safe to print.  Newlines and tabs are
    /// kept, carriage returns are dropped, and every other byte that is not
    /// printable ASCII is shown as an escape such as `\x1b`, so the board
    /// cannot send the terminal control sequences.
    fn console(&mut self, bytes: &[u8]) -> String {
        let mut text = String::with_capacity(bytes.len());
        for &byte in bytes {
            match byte {
                b'\r' => continue,
                b'\n' => text.push('\n'),
                b'\t' | b' '..=b'~' => text.push(byte.into()),
                _ => write!(text, "\\x{byte:02x}").unwrap(),
            }
            self.mid_line = byte != b'\n';
        }
        text
    }

    /// One line of our own.
    fn line(&mut self, line: &str) -> String {
        format!("{}{line}\n", self.fresh_line())
    }

    /// Ends an unfinished line.
    fn fresh_line(&mut self) -> &'static str {
        if mem::take(&mut self.mid_line) { "\n" } else { "" }
    }
}

/// Standard output, shared by the threads that print.  Each call prints
/// without interruption from the others.
#[derive(Default)]
pub struct Terminal(Mutex<Screen>);

impl Terminal {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn console_output_is_escaped() {
        let mut screen = Screen::default();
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
        let mut screen = Screen::default();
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
}
