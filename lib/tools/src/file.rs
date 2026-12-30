//! `file`: what is in a file, by its first bytes.

use alloc::borrow::Cow;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// How many bytes are looked at.
pub const HEAD_LEN: usize = 6000;

/// What a file is, in words and as a MIME type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Kind {
    pub words: Cow<'static, str>,
    pub mime: &'static str,
}

const BYTES: &str = "application/octet-stream";
const PLAIN: &str = "text/plain";
const LATIN: &str = "text/plain;charset=iso-8859-1";
const TROFF: &str = "text/troff";

/// A directory, which is asked for before anything is read.
pub const DIRECTORY: Kind = Kind::new("directory", BYTES);

/// A device, from which nothing is read.
pub const DEVICE: Kind = Kind::new("device", BYTES);

/// What containers begin with and have at a place behind it, between which is a length.
const CONTAINERS: [(&[u8], usize, &[u8], Kind); 5] = [
    (b"RIFF", 8, b"WAVEfmt ", Kind::new("WAVE sound", "audio/wav")),
    (b"RIFF", 8, b"AVI LIST", Kind::new("AVI video", "video/x-msvideo")),
    (b"RIFF", 8, b"WEBPVP8", Kind::new("WebP image", "image/webp")),
    (b"FORM", 8, b"AIFF", Kind::new("AIFF sound", "audio/aiff")),
    (b"\0\0", 4, b"ftyp", Kind::new("MP4 video or sound", "video/mp4")),
];

/// What files of a kind begin with.
const MARKS: [(&[u8], Kind); 31] = [
    (b"\x1f\x8b", Kind::new("gzip compressed", "application/gzip")),
    (b"\x1f\x9d", Kind::new("compress compressed", "application/x-compress")),
    (b"BZh", Kind::new("bzip2 compressed", "application/x-bzip2")),
    (b"\xfd7zXZ\0", Kind::new("xz compressed", "application/x-xz")),
    (b"\x28\xb5\x2f\xfd", Kind::new("zstd compressed", "application/zstd")),
    (b"PK\x03\x04", Kind::new("zip archive", "application/zip")),
    (b"PK\x05\x06", Kind::new("empty zip archive", "application/zip")),
    (b"!<arch>\n", Kind::new("ar archive", "application/x-archive")),
    (b"070701", Kind::new("cpio archive", "application/x-cpio")),
    (b"070702", Kind::new("cpio archive", "application/x-cpio")),
    (b"070707", Kind::new("cpio archive", "application/x-cpio")),
    (b"\x89PNG\r\n\x1a\n", Kind::new("PNG image", "image/png")),
    (b"GIF87a", Kind::new("GIF image", "image/gif")),
    (b"GIF89a", Kind::new("GIF image", "image/gif")),
    (b"\xff\xd8\xff", Kind::new("JPEG image", "image/jpeg")),
    (b"II\x2a\0", Kind::new("TIFF image", "image/tiff")),
    (b"MM\0\x2a", Kind::new("TIFF image", "image/tiff")),
    (b"%PDF-", Kind::new("PDF", "application/pdf")),
    (b"%!PS", Kind::new("PostScript", "application/postscript")),
    (b"fLaC", Kind::new("FLAC sound", "audio/flac")),
    (b"OggS", Kind::new("Ogg stream", "application/ogg")),
    (b"ID3", Kind::new("MP3 sound", "audio/mpeg")),
    (b"\xd0\x0d\xfe\xed", Kind::new("device tree", BYTES)),
    (b"IWAD", Kind::new("Doom game data", BYTES)),
    (b"PWAD", Kind::new("Doom game data", BYTES)),
    (b"\0asm", Kind::new("WebAssembly program", "application/wasm")),
    (b"\xef\xbb\xbf", Kind::new("UTF-8 text with a byte order mark", PLAIN)),
    (b"\xff\xfe\0\0", Kind::new("UTF-32 text, little-endian", "text/plain;charset=utf-32")),
    (b"\0\0\xfe\xff", Kind::new("UTF-32 text, big-endian", "text/plain;charset=utf-32")),
    (b"\xff\xfe", Kind::new("UTF-16 text, little-endian", "text/plain;charset=utf-16")),
    (b"\xfe\xff", Kind::new("UTF-16 text, big-endian", "text/plain;charset=utf-16")),
];

/// The scripts that are told apart, by the names and the ranges of Unicode's blocks.
const SCRIPTS: [(u32, u32, &str); 39] = [
    (0x0080, 0x024f, "Latin"),
    (0x0370, 0x03ff, "Greek"),
    (0x0400, 0x052f, "Cyrillic"),
    (0x0530, 0x058f, "Armenian"),
    (0x0590, 0x05ff, "Hebrew"),
    (0x0600, 0x06ff, "Arabic"),
    (0x0700, 0x074f, "Syriac"),
    (0x0750, 0x077f, "Arabic"),
    (0x0780, 0x07bf, "Thaana"),
    (0x07c0, 0x07ff, "NKo"),
    (0x0900, 0x097f, "Devanagari"),
    (0x0980, 0x09ff, "Bengali"),
    (0x0a00, 0x0a7f, "Gurmukhi"),
    (0x0a80, 0x0aff, "Gujarati"),
    (0x0b00, 0x0b7f, "Oriya"),
    (0x0b80, 0x0bff, "Tamil"),
    (0x0c00, 0x0c7f, "Telugu"),
    (0x0c80, 0x0cff, "Kannada"),
    (0x0d00, 0x0d7f, "Malayalam"),
    (0x0d80, 0x0dff, "Sinhala"),
    (0x0e00, 0x0e7f, "Thai"),
    (0x0e80, 0x0eff, "Lao"),
    (0x0f00, 0x0fff, "Tibetan"),
    (0x1000, 0x109f, "Myanmar"),
    (0x10a0, 0x10ff, "Georgian"),
    (0x1100, 0x11ff, "Hangul"),
    (0x1200, 0x137f, "Ethiopic"),
    (0x13a0, 0x13ff, "Cherokee"),
    (0x1780, 0x17ff, "Khmer"),
    (0x1800, 0x18af, "Mongolian"),
    (0x1e00, 0x1eff, "Latin"),
    (0x1f00, 0x1fff, "Greek"),
    (0x3040, 0x309f, "Hiragana"),
    (0x30a0, 0x30ff, "Katakana"),
    (0x3100, 0x312f, "Bopomofo"),
    (0x3400, 0x4dbf, "CJK"),
    (0x4e00, 0x9fff, "CJK"),
    (0xac00, 0xd7af, "Hangul"),
    (0xf900, 0xfaff, "CJK"),
];

/// How many scripts are named.
const SCRIPTS_MAX: usize = 3;

/// Requests with which a text for `troff` begins.
const REQUESTS: [&[u8]; 12] =
    [b"\\\"", b"TL", b"LP", b"PP", b"SH", b"NH", b"de", b"ds", b"nr", b"so", b"if", b"ft"];

/// Words at the start of lines, without what is before them, that Rust and C have.
const RUST: [&[u8]; 10] =
    [b"pub ", b"fn ", b"impl ", b"impl<", b"mod ", b"#[", b"#![", b"use ", b"let ", b"///"];

/// How many of the [`RUST`] words, from the first on, few other languages have.
const RUST_ONLY: usize = 7;
const C: [&[u8]; 11] = [
    b"#include",
    b"#define",
    b"#ifdef",
    b"#ifndef",
    b"typedef ",
    b"static ",
    b"struct ",
    b"void ",
    b"void\n",
    b"int ",
    b"char ",
];

/// How many lines a language needs.
const LINES_MIN: usize = 3;

/// The names that headers of mail have.
const HEADERS: [&str; 7] = ["from", "to", "date", "subject", "received", "message-id", "sender"];

impl Kind {
    const fn new(words: &'static str, mime: &'static str) -> Kind {
        Kind { words: Cow::Borrowed(words), mime }
    }

    /// What the file is that begins with `head`, which has [`HEAD_LEN`] bytes if the file is longer.
    pub fn of(head: &[u8]) -> Kind {
        if head.is_empty() {
            return Kind::new("empty", PLAIN);
        }
        let is_there =
            |at: usize, mark: &[u8]| head.get(at..).is_some_and(|at| at.starts_with(mark));
        if let Some((_, kind)) = MARKS.iter().find(|(mark, _)| head.starts_with(mark)) {
            return kind.clone();
        }
        if let Some((.., kind)) = CONTAINERS
            .iter()
            .find(|(start, at, mark, _)| head.starts_with(start) && is_there(*at, mark))
        {
            return kind.clone();
        }
        let found = [elf, dos, tar, image, script];
        if let Some(kind) = found.iter().find_map(|kind| kind(head)) {
            return kind;
        }
        let Some(text) = text(head) else { return Kind::new("binary", BYTES) };
        let found = [manual, mail, html, source, font, english];
        let is_utf8 = matches!(text, Cow::Borrowed(_));
        found.iter().find_map(|kind| kind(&text)).unwrap_or_else(|| {
            if is_utf8 { characters(&text) } else { Kind::new("Latin-1 text", LATIN) }
        })
    }
}

fn elf(head: &[u8]) -> Option<Kind> {
    let rest = head.strip_prefix(b"\x7fELF")?;
    let is_big = rest.get(1) == Some(&2);
    let word = |at: usize| {
        let bytes = [*head.get(at)?, *head.get(at + 1)?];
        Some(if is_big { u16::from_be_bytes(bytes) } else { u16::from_le_bytes(bytes) })
    };
    let bits = if rest.first() == Some(&2) { 64 } else { 32 };
    let what = match word(16) {
        Some(1) => "object",
        Some(2) => "program",
        Some(3) => "library or program",
        Some(4) => "dump",
        _ => "file",
    };
    let machine = match word(18) {
        Some(3) => "x86".into(),
        Some(8) => "MIPS".into(),
        Some(20 | 21) => "PowerPC".into(),
        Some(40) => "ARM".into(),
        Some(62) => "x86-64".into(),
        Some(183) => "aarch64".into(),
        Some(243) => "RISC-V".into(),
        Some(other) => format!("machine {other}"),
        None => "unknown machine".into(),
    };
    let words = format!("ELF {what}, {bits} bits, {machine}").into();
    Some(Kind { words, mime: "application/x-elf" })
}

/// A program for DOS or Windows has a place in it at which another header may be.
fn dos(head: &[u8]) -> Option<Kind> {
    let is_dos = head.starts_with(b"MZ") && head.len() >= 64;
    is_dos.then(|| {
        Kind::new("DOS or Windows program", "application/vnd.microsoft.portable-executable")
    })
}

fn tar(head: &[u8]) -> Option<Kind> {
    tar::Header::new(head.first_chunk()?)?;
    Some(Kind::new("tar archive", "application/x-tar"))
}

/// Five fields of eleven places and a blank: the depth or the channels, and the corners.  A word in
/// front says that what follows them is compressed.
fn image(head: &[u8]) -> Option<Kind> {
    if let Some(head) = head.strip_prefix(b"compressed\n") {
        return image(head).map(|_| Kind::new("compressed Plan 9 image", BYTES));
    }
    let mut fields = head.get(..60)?.chunks(12).map(|field| {
        let (text, blank) = field.split_at(11);
        let text = core::str::from_utf8(text).ok()?.trim_start();
        (blank == b" " && !text.is_empty()).then_some(text)
    });
    let depth = fields.next()??;
    let is_depth = match depth.parse::<u32>() {
        Ok(depth) => depth <= 5,
        Err(_) => depth.as_bytes().chunks(2).all(|channel| {
            matches!(channel, [b'r' | b'g' | b'b' | b'k' | b'a' | b'm' | b'x', b'1'..=b'8'])
        }),
    };
    let are_corners = fields.all(|field| field.is_some_and(|field| field.parse::<i32>().is_ok()));
    (is_depth && are_corners)
        .then(|| Kind { words: format!("Plan 9 image or subfont, {depth}").into(), mime: BYTES })
}

/// A text that names the program that runs it.
fn script(head: &[u8]) -> Option<Kind> {
    let line = head.strip_prefix(b"#!")?.split(|&byte| byte == b'\n').next()?;
    let line = core::str::from_utf8(line).ok()?;
    let mut words = line.split_ascii_whitespace();
    let mut program = words.next().filter(|path| path.starts_with('/'))?.rsplit('/').next()?;
    if program == "env" {
        program =
            words.find(|word| !word.starts_with('-') && !word.contains('=')).unwrap_or(program);
    }
    let is_plain = !program.is_empty() && program.bytes().all(|byte| byte.is_ascii_graphic());
    is_plain.then(|| Kind { words: format!("{program} script").into(), mime: PLAIN })
}

/// All of `head` as text, but for a character that is cut at its end.  What isn't UTF-8 can be Latin-1.
fn text(head: &[u8]) -> Option<Cow<'_, str>> {
    let text = match core::str::from_utf8(head) {
        Ok(text) => text,
        Err(err) if err.error_len().is_none() => {
            core::str::from_utf8(&head[..err.valid_up_to()]).ok()?
        }
        Err(_) => return latin(head).map(Cow::Owned),
    };
    (!text.is_empty() && !text.contains('\0')).then_some(Cow::Borrowed(text))
}

/// `head` as Latin-1, if no byte is a control character and three of four are ASCII.
fn latin(head: &[u8]) -> Option<String> {
    let is_control = |byte: &u8| char::from(*byte).is_control() && !byte.is_ascii_whitespace();
    let ascii = head.iter().filter(|byte| byte.is_ascii()).count();
    let is_latin = !head.iter().any(is_control) && ascii * 4 >= head.len() * 3;
    is_latin.then(|| head.iter().copied().map(char::from).collect())
}

/// The lines of `text`, without the last one if the end of what was looked at may have cut it.
fn whole_lines(text: &str) -> core::str::Lines<'_> {
    let is_cut = text.len() + 4 > HEAD_LEN;
    let end = if is_cut { text.rfind('\n').unwrap_or(0) } else { text.len() };
    text[..end].lines()
}

fn manual(text: &str) -> Option<Kind> {
    let request = text.as_bytes().strip_prefix(b".")?;
    if request.starts_with(b"TH ") {
        return Some(Kind::new("manual page", TROFF));
    }
    let is_request = |name: &&[u8]| {
        let rest = request.strip_prefix(*name);
        rest.is_some_and(|rest| {
            *name == b"\\\"" || rest.first().is_none_or(u8::is_ascii_whitespace)
        })
    };
    REQUESTS.iter().any(is_request).then(|| Kind::new("troff text", TROFF))
}

fn mail(text: &str) -> Option<Kind> {
    if text.starts_with("From ") {
        return Some(Kind::new("mailbox", "application/mbox"));
    }
    let lines = whole_lines(text).take_while(|line| !line.is_empty());
    let mut count = 0;
    for line in lines.filter(|line| !line.starts_with([' ', '\t'])) {
        let (name, _) = line.split_once(':')?;
        count += usize::from(HEADERS.iter().any(|header| header.eq_ignore_ascii_case(name)));
    }
    (count >= 3).then(|| Kind::new("mail", "message/rfc822"))
}

fn html(text: &str) -> Option<Kind> {
    let text = text.trim_start().as_bytes();
    let starts =
        |mark: &[u8]| text.get(..mark.len()).is_some_and(|start| start.eq_ignore_ascii_case(mark));
    (starts(b"<!doctype html") || starts(b"<html")).then(|| Kind::new("HTML", "text/html"))
}

fn source(text: &str) -> Option<Kind> {
    let count = |words: &[&[u8]]| {
        let lines = text.split_inclusive('\n').map(|line| line.trim_start().as_bytes());
        lines.filter(|line| words.iter().any(|word| line.starts_with(word))).count()
    };
    let (rust, c) = (count(&RUST), count(&C));
    let is_rust = rust > c && count(&RUST[..RUST_ONLY]) > 0;
    if (if is_rust { rust } else { c }) < LINES_MIN || !text.contains([';', '{']) {
        return None;
    }
    Some(if is_rust {
        Kind::new("Rust source", "text/x-rust")
    } else {
        Kind::new("C source", "text/x-c")
    })
}

/// A height and an ascent, and then lines of a range, perhaps an offset, and a file.
fn font(text: &str) -> Option<Kind> {
    let is_number = |word: &&str| {
        word.strip_prefix("0x")
            .map_or_else(|| word.parse(), |hex| u32::from_str_radix(hex, 16))
            .is_ok()
    };
    let mut lines = whole_lines(text);
    let sizes: Vec<&str> = lines.next()?.split_ascii_whitespace().collect();
    if sizes.len() != 2 || !sizes.iter().all(|size| size.parse::<u32>().is_ok()) {
        return None;
    }
    let is_range = |line: &str| {
        let words: Vec<&str> = line.split_ascii_whitespace().collect();
        words.split_last().is_some_and(|(name, numbers)| {
            matches!(numbers.len(), 2 | 3) && numbers.iter().all(is_number) && !is_number(name)
        })
    };
    (is_range(lines.next()?) && lines.all(is_range)).then(|| Kind::new("Plan 9 font", PLAIN))
}

fn english(text: &str) -> Option<Kind> {
    if text.len() < 100 || !text.is_ascii() {
        return None;
    }
    let mut counts = [0; 26];
    for letter in text.bytes().filter(u8::is_ascii_alphabetic) {
        counts[usize::from(letter.to_ascii_lowercase() - b'a')] += 1;
    }
    let letters: usize = counts.iter().sum();
    let blanks = text.bytes().filter(u8::is_ascii_whitespace).count();
    let is_frequent = |letter: u8| {
        let count = counts[usize::from(letter - b'a')];
        counts.iter().filter(|&&other| other > count).count() < 5
    };
    let is_english = (letters + blanks) * 5 >= text.len() * 4
        && blanks * 12 >= text.len()
        && is_frequent(b'e')
        && is_frequent(b't');
    is_english.then(|| Kind::new("English text", PLAIN))
}

/// What is known of a text that is nothing else.
fn characters(text: &str) -> Kind {
    let mut scripts: Vec<&str> = Vec::new();
    for letter in text.chars().filter(|letter| !letter.is_ascii()) {
        let number = u32::from(letter);
        let script = SCRIPTS.iter().find(|&&(low, high, _)| (low..=high).contains(&number));
        if let Some(&(_, _, name)) = script
            && !scripts.contains(&name)
        {
            scripts.push(name);
        }
    }
    let mut words = String::from(if text.is_ascii() { "ASCII text" } else { "UTF-8 text" });
    if scripts.len() > SCRIPTS_MAX {
        words.push_str(", many scripts");
    } else if !scripts.is_empty() {
        words.push_str(", ");
        words.push_str(&scripts.join(" and "));
    }
    let is_control = |letter: char| letter.is_control() && !letter.is_ascii_whitespace();
    if text.contains(is_control) {
        words.push_str(", with control characters");
    }
    Kind { words: words.into(), mime: PLAIN }
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::{HEAD_LEN, Kind};

    fn words(head: &[u8]) -> String {
        Kind::of(head).words.into()
    }

    #[test]
    fn marks_tell_formats() {
        for (head, wanted) in [
            (&b""[..], "empty"),
            (b"\x1f\x8b\x08\0", "gzip compressed"),
            (b"\x89PNG\r\n\x1a\n\0\0", "PNG image"),
            (b"RIFF\x10\0\0\0WAVEfmt \x10", "WAVE sound"),
            (b"\xd0\x0d\xfe\xed\0\0", "device tree"),
            (b"\xff\xfe\0\0a\0\0\0", "UTF-32 text, little-endian"),
            (b"\xff\xfea\0", "UTF-16 text, little-endian"),
            (b"a\0b", "binary"),
            (b"\x80\x81\x82", "binary"),
            (b"MZ", "ASCII text"),
            (b"#!/bin/rc\necho", "rc script"),
            (b"#! /usr/bin/env python3 -I\n", "python3 script"),
            (b"#!\n", "ASCII text"),
            (b"#!/usr/bin/env -S A=b python3 -I\n", "python3 script"),
            (b"#![no_std]\n", "ASCII text"),
            (b"RIFF\x10\0\0\0AVI LIST", "AVI video"),
            (b"RIFF\x10\0\0\0WEBPVP8 ", "WebP image"),
            (b"FORM\0\0\0\x10AIFFCOMM", "AIFF sound"),
            (b"\0\0\0\x18ftypisom", "MP4 video or sound"),
            (b"the new AIFF format", "ASCII text"),
            (b"the ftyp box", "ASCII text"),
            (b"compressed\nor not", "ASCII text"),
            (b"070701", "cpio archive"),
            (b"Gr\xfc\xdfe aus K\xf6ln, viele", "Latin-1 text"),
            (b"Gr\xfc\xdfe aus K\x81ln, viele", "binary"),
            (b"          8           0           0          10          10 x", "ASCII text"),
        ] {
            assert_eq!(words(head), wanted, "{head:?}");
        }
    }

    #[test]
    fn programs_say_their_machine() {
        let elf = |class: u8, order: u8, bytes: [u8; 4]| {
            let mut head = [b"\x7fELF".as_slice(), &[class, order], &[0; 10]].concat();
            head.extend(bytes);
            words(&head)
        };
        assert_eq!(elf(2, 1, [2, 0, 183, 0]), "ELF program, 64 bits, aarch64");
        assert_eq!(elf(2, 1, [1, 0, 243, 0]), "ELF object, 64 bits, RISC-V");
        assert_eq!(elf(2, 1, [4, 0, 62, 0]), "ELF dump, 64 bits, x86-64");
        assert_eq!(elf(1, 2, [0, 3, 0, 20]), "ELF library or program, 32 bits, PowerPC");
        assert_eq!(elf(2, 1, [2, 0, 0, 1]), "ELF program, 64 bits, machine 256");
        assert_eq!(words(b"\x7fELF"), "ELF file, 32 bits, unknown machine");
    }

    #[test]
    fn images_and_fonts_are_known() {
        let image =
            |depth: &str| format!("{depth:>11} {:>11} {:>11} {:>11} {:>11} ", 0, -1, 10, 20);
        assert_eq!(words(image("k8").as_bytes()), "Plan 9 image or subfont, k8");
        assert_eq!(words(image("r5g6b5").as_bytes()), "Plan 9 image or subfont, r5g6b5");
        assert_eq!(words(image("3").as_bytes()), "Plan 9 image or subfont, 3");
        let compressed = ["compressed\n", &image("k8")].concat();
        assert_eq!(words(compressed.as_bytes()), "compressed Plan 9 image");
        assert_eq!(words(image("3").replace("-1", " x").as_bytes()), "ASCII text");
        assert_eq!(words(image("9").as_bytes()), "ASCII text");
        assert_eq!(words(image("q8").as_bytes()), "ASCII text");
        assert_eq!(words(b"16 12\n0x0000 0x00ff latin1.8x16\n"), "Plan 9 font");
        assert_eq!(words(b"16 12\n0 255 0 a\n256 511 b\n"), "Plan 9 font");
        for text in ["16 12\n1 2\n", "2 3\n1 2 3\n4 5 6\n", "2 3\n1 2 a\n4 5 6\n", "2 3 4\n1 2 a\n"]
        {
            assert_eq!(words(text.as_bytes()), "ASCII text");
        }
    }

    #[test]
    fn texts_are_told_apart() {
        let english = "It was the best of times, it was the worst of times, it was the age of \
                       wisdom, it was the age of foolishness.\n";
        for (text, wanted) in [
            ("abc\n", "ASCII text"),
            ("a\x07", "ASCII text, with control characters"),
            (english, "English text"),
            (".TH LS 1\n", "manual page"),
            (".\\\" a\n", "troff text"),
            (".profile", "ASCII text"),
            (".debug { color: red }", "ASCII text"),
            (".SH\nx", "troff text"),
            (".THE", "ASCII text"),
            ("use a;\nuse b;\nuse c;\n", "ASCII text"),
            ("/// a\n/// b\n/// c\n/// d\nint a;\nint b;\nint c;\n", "C source"),
            ("#![no_std]\nuse a;\nuse b;\n", "Rust source"),
            ("use a;\nfn b() {}\n", "ASCII text"),
            ("From a Mon\nTo: b\n", "mailbox"),
            ("From: a\nTo: b\n c\nSubject: d\n\nx", "mail"),
            ("From: a\nTo: b\n\nSubject: d\n", "ASCII text"),
            ("\n<!DOCTYPE html>", "HTML"),
            ("<HTML>", "HTML"),
            ("//! A.\nuse b;\n\npub fn c() {\n    let d = 1;\n}\n", "Rust source"),
            ("#include <u.h>\n\nvoid\nmain(void)\n{\n\tint a;\n}\n", "C source"),
            ("int the\nint end\nint text\n", "ASCII text"),
            ("Grüße", "UTF-8 text, Latin"),
            ("да, για", "UTF-8 text, Cyrillic and Greek"),
            ("“a”", "UTF-8 text"),
            ("é да για 한", "UTF-8 text, many scripts"),
            ("é да για", "UTF-8 text, Latin and Cyrillic and Greek"),
        ] {
            assert_eq!(words(text.as_bytes()), wanted, "{text:?}");
        }
    }

    #[test]
    fn a_character_may_be_cut_at_the_end() {
        let text = "é".repeat(HEAD_LEN);
        assert_eq!(words(&text.as_bytes()[..HEAD_LEN - 1]), "UTF-8 text, Latin");
        assert_eq!(words(b"\xc3"), "binary");
        let mail = format!("From: a\nTo: b\nDate: c\n{:5980}", "X").replace(' ', "x");
        assert!(mail.len() > HEAD_LEN);
        assert_eq!(words(&mail.as_bytes()[..HEAD_LEN]), "mail");
    }

    #[test]
    fn any_start_of_anything_has_an_answer() {
        let mut seed = 7u32;
        let starts = [&b"\x7fELF"[..], b"#!", b".TH", b"From", b"16 12\n", b"", b"MZ", b"RIFF"];
        for round in 0..if cfg!(miri) { 50 } else { 20_000 } {
            let mut head = Vec::from(starts[round % starts.len()]);
            for _ in 0..round % 90 {
                seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                head.push(if round % 3 == 0 { seed >> 24 } else { seed >> 25 } as u8);
            }
            assert!(!Kind::of(&head).words.is_empty());
        }
    }
}
