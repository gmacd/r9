//! Pages of the manual, set for a terminal.
//!
//! A page is written with the macros of Plan 9's man(6).  Words are filled into lines with a ragged
//! edge.  A terminal has one font, so of the fonts only the quotes around literals show.
//!
//! | request | meaning |
//! |---|---|
//! | `TH SH SS` | the head of the page, and headings |
//! | `PP LP P TP IP HP TF` | paragraphs, with a tag or an indent |
//! | `PD RS RE` | the distance between them, and their edge |
//! | `B I R SM L BI BR IB IR RB RI LR RL` | words in fonts |
//! | `EX EE nf fi br sp` | lines that are not filled, and ends of lines |
//! | `DT ft` | nothing |

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(test)]
extern crate std;

mod layout;
#[cfg(test)]
mod tests;
mod text;

use alloc::string::String;
use alloc::vec::Vec;

use layout::Layout;
use text::{arguments, plain};

/// What the middle of a page's first line says if the page doesn't.
const SYSTEM: &str = "r9";

/// How far text is from the edge, and how far a paragraph is indented if nothing says so.
const INDENT: usize = 5;

/// How far the heading of a part of a section is from the edge.
const PART_INDENT: usize = 3;

/// `page` in lines of `width` characters at most, where words allow that.
pub fn format(page: &str, width: usize) -> String {
    let mut setter = Setter::new(width);
    for line in page.lines() {
        setter.line(line);
    }
    setter.layout.finish()
}

/// The names that the NAME section of `page` gives, and what it says about them.
pub fn names(page: &str) -> (Vec<String>, String) {
    let section = page.lines().skip_while(|line| *line != ".SH NAME").skip(1);
    let mut text = String::new();
    for line in section.take_while(|line| !line.starts_with(".SH")) {
        text += line;
        text.push(' ');
    }
    let (names, about) = text.split_once("\\-").unwrap_or((&text, ""));
    let names = names.split(',').map(|name| plain(name.trim())).filter(|name| !name.is_empty());
    (names.collect(), plain(about.trim()))
}

/// What the next line of text is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Next {
    Text,
    /// The tag of a paragraph.
    Tag,
}

struct Setter {
    layout: Layout,
    /// The most that a paragraph is indented by from the edge, and the edge from the left.
    width: usize,
    next: Next,
    /// The indent of paragraphs that is remembered.
    indent: usize,
    /// Whether there are empty lines between paragraphs.
    is_spaced: bool,
    /// How far the edge has been moved in.
    edge: usize,
    /// The edges and indents around that one.
    outer: Vec<(usize, usize)>,
}

impl Setter {
    fn new(width: usize) -> Setter {
        Setter {
            layout: Layout::new(width, INDENT),
            width,
            next: Next::Text,
            indent: INDENT,
            is_spaced: true,
            edge: 0,
            outer: Vec::new(),
        }
    }

    /// Set a line of the page, and return false if it is a request that isn't known.
    fn line(&mut self, line: &str) -> bool {
        match line.strip_prefix('.') {
            Some(request) => self.request(request),
            None => {
                self.text(&plain(line));
                true
            }
        }
    }

    fn request(&mut self, request: &str) -> bool {
        let request = request.trim_start();
        let (name, rest) = request.split_once([' ', '\t']).unwrap_or((request, ""));
        let words = arguments(rest);
        let word = |at: usize| words.get(at).map_or("", |word| word.as_str());
        let width = self.width;
        let number = |at: usize| word(at).parse().ok().map(|number: usize| number.min(width));
        match name {
            "" => {}
            _ if name.starts_with("\\\"") => {}
            "TH" => {
                let extra = if word(2).is_empty() { SYSTEM } else { word(2) };
                self.layout.head(&alloc::format!("{}({})", word(0), word(1)), extra);
            }
            "SH" => self.heading(&words.join(" "), 0),
            "SS" => self.heading(&words.join(" "), PART_INDENT),
            "PP" | "LP" | "P" => {
                self.indent = INDENT;
                self.paragraph(0);
            }
            "TP" => {
                self.set_indent(number(0));
                self.tagged();
            }
            "IP" => {
                self.set_indent(number(1));
                if word(0).is_empty() {
                    self.paragraph(self.indent);
                } else {
                    self.tagged();
                    self.text(word(0));
                }
            }
            "HP" => {
                self.set_indent(number(0));
                self.paragraph(self.indent);
                self.layout.start_line_at(INDENT + self.edge);
            }
            "TF" => {
                self.paragraph(0);
                self.indent = width.min(word(0).chars().count() + 2);
                self.is_spaced = false;
            }
            "PD" => self.is_spaced = number(0) != Some(0),
            "RS" => {
                self.outer.push((self.edge, self.indent));
                self.edge = width.min(self.edge + number(0).unwrap_or(self.indent));
                self.indent = INDENT;
                self.layout.set_indent(INDENT + self.edge);
            }
            "RE" => {
                (self.edge, self.indent) = self.outer.pop().unwrap_or((0, INDENT));
                self.layout.set_indent(INDENT + self.edge);
            }
            "B" | "I" | "R" | "SM" if !words.is_empty() => self.text(&words.join(" ")),
            "L" if !words.is_empty() => self.text(&alloc::format!("`{}'", words.join(" "))),
            "BI" | "BR" | "IB" | "IR" | "RB" | "RI" => self.text(&words.concat()),
            "LR" => self.text(&alloc::format!("`{}'{}", word(0), word(1))),
            "RL" => self.text(&alloc::format!("{}`{}'{}", word(0), word(1), word(2))),
            "EX" | "nf" => self.layout.set_filled(false),
            "EE" | "fi" => self.layout.set_filled(true),
            "br" => self.layout.end_line(),
            "sp" => self.layout.space(),
            "B" | "I" | "R" | "SM" | "L" | "DT" | "ft" => {}
            _ => return false,
        }
        true
    }

    fn text(&mut self, text: &str) {
        match core::mem::replace(&mut self.next, Next::Text) {
            Next::Text => self.layout.text(text),
            Next::Tag => self.layout.tag(text, INDENT + self.edge),
        }
    }

    fn set_indent(&mut self, indent: Option<usize>) {
        match indent {
            Some(0) => self.indent = INDENT,
            Some(indent) => self.indent = indent,
            None => {}
        }
    }

    fn heading(&mut self, words: &str, at: usize) {
        self.is_spaced = true;
        self.indent = INDENT;
        self.edge = 0;
        self.outer.clear();
        self.next = Next::Text;
        self.layout.set_filled(true);
        self.layout.space();
        self.layout.heading(words, at);
        self.layout.set_indent(INDENT);
    }

    fn paragraph(&mut self, indent: usize) {
        self.next = Next::Text;
        self.layout.end_line();
        if self.is_spaced {
            self.layout.space();
        }
        self.layout.set_indent(INDENT + self.edge + indent);
    }

    fn tagged(&mut self) {
        self.paragraph(self.indent);
        self.next = Next::Tag;
    }
}
