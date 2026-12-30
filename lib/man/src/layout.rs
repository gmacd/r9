//! Words in lines.

use alloc::string::String;

use crate::text::{FIXED_BLANK, JOINED};

/// The distance of the places that a tab goes to in lines that are not filled.
const TAB: usize = 5;

pub struct Layout {
    out: String,
    width: usize,
    /// Where lines start.
    indent: usize,
    line: String,
    /// The characters in `line`, which has its blanks at the start.
    len: usize,
    /// Whether the next word follows the last without a blank.
    is_joined: bool,
    is_filled: bool,
    /// Whether an empty line comes before the next.
    has_space: bool,
    /// Whether the last line is a heading, which no empty line follows.
    is_after_heading: bool,
}

impl Layout {
    pub fn new(width: usize, indent: usize) -> Layout {
        Layout {
            out: String::new(),
            width,
            indent,
            line: String::new(),
            len: 0,
            is_joined: false,
            is_filled: true,
            has_space: false,
            is_after_heading: false,
        }
    }

    /// All that was set.
    pub fn finish(mut self) -> String {
        self.end_line();
        self.out
    }

    /// The first line of a page: `title` at both edges and `extra` in the middle.
    pub fn head(&mut self, title: &str, extra: &str) {
        let used = 2 * title.chars().count() + extra.chars().count();
        let blanks = self.width.saturating_sub(used).max(2);
        self.put(title);
        self.pad(blanks / 2);
        self.put(extra);
        self.pad(blanks - blanks / 2);
        self.put(title);
        self.end_line();
    }

    pub fn heading(&mut self, words: &str, at: usize) {
        self.start_line_at(at);
        self.put(words);
        self.end_line();
        self.is_after_heading = true;
    }

    pub fn end_line(&mut self) {
        self.is_joined = false;
        let line = core::mem::take(&mut self.line);
        self.len = 0;
        let line = line.trim_end();
        if line.is_empty() {
            return;
        }
        self.is_after_heading = false;
        let has_space = core::mem::take(&mut self.has_space);
        if !self.out.is_empty() && has_space {
            self.out.push('\n');
        }
        self.out.extend(line.chars().map(|c| if c == FIXED_BLANK { ' ' } else { c }));
        self.out.push('\n');
    }

    /// Have an empty line before the next, but not after a heading.
    pub fn space(&mut self) {
        self.end_line();
        self.has_space |= !self.is_after_heading;
    }

    pub fn set_filled(&mut self, is_filled: bool) {
        self.end_line();
        self.is_filled = is_filled;
    }

    pub fn set_indent(&mut self, indent: usize) {
        self.end_line();
        self.indent = indent;
    }

    /// Have the next line start at `at`, whatever the indent is.
    pub fn start_line_at(&mut self, at: usize) {
        self.end_line();
        self.pad(at);
        self.is_joined = true;
    }

    /// Put `text`, which is at `at`, before the paragraph that comes, on its line if there is room.
    pub fn tag(&mut self, text: &str, at: usize) {
        self.start_line_at(at);
        self.put(text);
        if self.len < self.indent {
            self.pad(self.indent - self.len);
            self.is_joined = true;
        } else {
            self.end_line();
        }
    }

    pub fn text(&mut self, text: &str) {
        let is_open = text.ends_with(JOINED);
        let text: String = text.chars().filter(|&c| c != JOINED).collect();
        let text = text.as_str();
        if self.is_filled && !text.is_empty() {
            if text.starts_with([' ', '\t']) {
                self.end_line();
                let blanks = text.len() - text.trim_start().len();
                self.pad(self.indent + blanks);
                self.is_joined = true;
            }
            text.split([' ', '\t'])
                .filter(|word| !word.is_empty())
                .for_each(|word| self.word(word));
            self.is_joined = is_open;
            return;
        }
        if text.is_empty() {
            self.space();
            return;
        }
        if self.len == 0 {
            self.pad(self.indent);
        }
        for c in text.chars() {
            if c == '\t' {
                let column = self.len.saturating_sub(self.indent);
                self.pad(TAB - column % TAB);
            } else {
                self.line.push(c);
                self.len += 1;
            }
        }
        if !is_open {
            self.end_line();
        }
    }

    fn word(&mut self, word: &str) {
        let len = word.chars().count();
        if self.len == 0 {
            self.pad(self.indent);
        } else if core::mem::take(&mut self.is_joined) {
        } else if self.len + 1 + len > self.width {
            self.end_line();
            self.pad(self.indent);
        } else {
            self.pad(1);
        }
        self.is_joined = false;
        self.put(word);
    }

    fn put(&mut self, text: &str) {
        for c in text.chars().filter(|&c| c != JOINED) {
            self.line.push(c);
            self.len += 1;
        }
    }

    fn pad(&mut self, count: usize) {
        self.line.extend(core::iter::repeat_n(' ', count));
        self.len += count;
    }
}
