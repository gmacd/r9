use super::*;
use crate::names::{ENTRY_LEN, HEADER_LEN, MAGIC, ROW_FAR, ROW_FILE, ROW_NONE, SUMMED, checksum};
use crate::records;

/// A table of `functions`, each a start, a length and a name.
fn table(functions: &[(u32, u32, &str)]) -> Vec<u8> {
    table_from(0, functions)
}

/// The same with starts that count from `base`.
pub(crate) fn table_from(base: u64, functions: &[(u32, u32, &str)]) -> Vec<u8> {
    let (mut entries, mut names) = (Vec::new(), Vec::new());
    for (start, len, name) in functions {
        for word in [*start, *len, names.len() as u32] {
            entries.extend(word.to_le_bytes());
        }
        names.extend(name.bytes().chain([0]));
    }
    let mut bytes = vec![0; HEADER_LEN];
    bytes[..4].copy_from_slice(&MAGIC.to_le_bytes());
    bytes[8..16].copy_from_slice(&base.to_le_bytes());
    bytes[16..20].copy_from_slice(&((entries.len() / ENTRY_LEN) as u32).to_le_bytes());
    bytes[20..24].copy_from_slice(&(names.len() as u32).to_le_bytes());
    bytes.extend(entries);
    bytes.extend(names);
    let sum = checksum(&bytes[SUMMED..]);
    bytes[4..SUMMED].copy_from_slice(&sum.to_le_bytes());
    bytes
}

/// The table `bytes`, which has no lines, with the call at `from` on in line 41 of `a/b.rs`, and
/// those from `to` on nowhere.
fn with_lines(bytes: Vec<u8>, from: u32, to: u32) -> Vec<u8> {
    with_files(bytes, from, to, b"a/b.rs\0")
}

/// The same with the first of `files`, which may break the format.
fn with_files(mut bytes: Vec<u8>, from: u32, to: u32, files: &[u8]) -> Vec<u8> {
    let none = u8::try_from((to - from) / 4).expect("it is near");
    let rows = [ROW_FILE, 0, ROW_FAR, 0, 82, ROW_NONE, none];
    for (at, len) in [(24, 1), (28, files.len()), (32, rows.len())] {
        bytes[at..at + 4].copy_from_slice(&(len as u32).to_le_bytes());
    }
    bytes.extend(from.to_le_bytes());
    bytes.extend([0; 4]);
    bytes.extend(files);
    bytes.extend(rows);
    let sum = checksum(&bytes[SUMMED..]);
    bytes[4..SUMMED].copy_from_slice(&sum.to_le_bytes());
    bytes
}

/// A line is that of a call, so the one of a return address is of the instruction before it, and
/// that of a crash has none.
#[test]
fn a_call_has_its_line() {
    let table = with_lines(functions(), 0x20c, 0x214);
    let text = "crash 7 p\nwhy x\npc 0x20c\nlr 0x210\nat 0x210\nat 0x214\nat 0x218\nat 0x20c";
    let place = "a/b.rs:41";
    let calls = format!("    never+0x10 {place}\n    never+0x14 {place}\n");
    let want = format!("7 p: x\n    never+0xc\n{calls}    never+0x18\n    never+0xc\n");
    assert_eq!(written(text, Ok(&table), |_| true), want);
    let old = "crash 7 p\nwhy x\npc 0x304\nlr 0x214\nat 0x210\nat 0x110";
    let want = format!(
        "    deep+0x4\n    never+0x14 perhaps {place}\n    never+0x10 {place}\n    start+0x10\n"
    );
    assert_eq!(written(old, Ok(&table), |_| true), format!("7 p: x\n{want}"));
    let lost = written(text, Ok(&table), |_| false);
    assert!(!lost.contains(place), "{lost}");
}

/// A path that is long is cut as a name is, and one that isn't whole makes no table.
#[test]
fn a_path_is_cut_or_refused() {
    let table = |files: &[u8]| with_files(functions(), 0x20c, 0x214, files);
    let long = "é".repeat(2000);
    let text = "crash 7 p\nwhy x\npc 0x300\nlr 0x210\nat 0x210";
    let found = written(text, Ok(&table(format!("{long}\0").as_bytes())), |_| true);
    let want = format!("    never+0x10 {}...:41\n", "é".repeat(NAME_MAX / 2));
    assert!(found.ends_with(&want), "{found}");
    assert!(Names::parse(&table(b"a\0b\0")).is_ok());
    for files in [&b"\0"[..], b"a", b"a\0b", b"a\0\0", b"\0a\0", b"a\n\0"] {
        assert!(Names::parse(&table(files)).is_err(), "{files:?}");
    }
}

/// What is written for the record `text`, whose last lines come as the kernel ends them.
fn written(text: &str, names: Result<&[u8], &str>, calls: impl FnMut(u64) -> bool) -> String {
    let text = format!("{text}\n\n");
    let crash = records(&text).next().flatten().expect("a record");
    let names = names.map(|bytes| Names::parse(bytes).expect("a table"));
    let mut out = String::new();
    write_stack(&mut out, &crash, names.as_ref().map_err(|why| *why), calls).unwrap();
    out
}

/// Functions that follow one another, but for a gap from 0x400 on.
fn functions() -> Vec<u8> {
    table(&[(0x100, 0x100, "start"), (0x200, 0x100, "never"), (0x300, 0x100, "deep")])
}

#[test]
fn each_address_has_its_function() {
    let text = "crash 7 my prog\nwhy fault: x\ntext /bin/p\npc 0x300\nlr 0x210\nat 0x210\nat 0x104";
    let want = "7 my prog: fault: x\n    deep+0x0\n    never+0x10\n    start+0x4\n";
    assert_eq!(written(text, Ok(&functions()), |_| true), want);
}

#[test]
fn a_call_at_the_end_of_a_function_is_not_in_the_next() {
    let text = "crash 7 p\nwhy x\npc 0x300\nlr 0x300\nat 0x300\nat 0x200\nat 0x400\nat 0x100";
    let want =
        "7 p: x\n    deep+0x0\n    never+0x100\n    start+0x100\n    deep+0x100\n    0x100\n";
    assert_eq!(written(text, Ok(&functions()), |_| true), want);
}

#[test]
fn the_link_register_is_perhaps_a_caller() {
    let show = |lr: &str| {
        let text = format!("crash 7 p\nwhy x\npc 0x304\nlr {lr}\nat 0x210");
        let text = written(&text, Ok(&functions()), |_| true);
        text.strip_prefix("7 p: x\n    deep+0x4\n").unwrap().to_string()
    };
    assert_eq!(show("0x210"), "    never+0x10\n");
    assert_eq!(show("0x0"), "    never+0x10\n");
    assert_eq!(show("0x110"), "    start+0x10 perhaps\n    never+0x10\n");
    assert_eq!(show("0x500"), "    0x500 perhaps\n    never+0x10\n");
    assert_eq!(show("0x300"), "    never+0x100 perhaps\n    never+0x10\n");
    for own in ["0x304", "0x3a0", "0x400"] {
        assert_eq!(show(own), "    never+0x10\n", "{own}");
    }
    assert_eq!(show("0x404"), "    0x404 perhaps\n    never+0x10\n");
    let lost = written("crash 7 p\nwhy x\npc 0x0\nlr 0x500\nat 0x210", Ok(&functions()), |_| true);
    assert_eq!(lost, "7 p: x\n    0x0\n    0x500 perhaps\n    never+0x10\n");
    let alone = written("crash 7 p\nwhy x\npc 0x304\nlr 0x110", Ok(&functions()), |_| true);
    assert_eq!(alone, "7 p: x\n    deep+0x4\n    start+0x10 perhaps\n");
}

#[test]
fn what_a_note_interrupted_is_apart() {
    let text = "crash 7 p\nwhy x\npc 0x304\nlr 0x210\nat 0x210\n\
                in note\npc 0x208\nlr 0x110\nat 0x110";
    let want = "7 p: x\n    deep+0x4\n    never+0x10\n  in a note handler, which interrupted\n    \
                never+0x8\n    start+0x10\n";
    assert_eq!(written(text, Ok(&functions()), |_| true), want);
}

#[test]
fn a_damaged_stack_is_noticed() {
    let text = "crash 7 p\nwhy x\ntext /bin/p\npc 0x304\nlr 0x210\nat 0x210\nat 0x110";
    let want = "7 p: x\n    the stack is damaged: a return address follows no call\n    \
                deep+0x4\n    never+0x10\n    0x110\n";
    assert_eq!(written(text, Ok(&functions()), |at| at != 0x110), want);
    let note = "crash 7 p\nwhy x\npc 0x304\nlr 0x0\nin note\npc 0x204\nlr 0x0\nat 0x110";
    let said = written(note, Ok(&functions()), |_| false);
    assert!(said.contains("\n    the stack is damaged: "), "{said}");
    let old = "crash 7 p\nwhy x\npc 0x304\nlr 0x500\nat 0x210";
    let said = written(old, Ok(&functions()), |at| at == 0x210);
    assert_eq!(said, "7 p: x\n    deep+0x4\n    0x500 perhaps\n    never+0x10\n");
}

#[test]
fn without_names_the_addresses_stay() {
    let text = "crash 7 p\nwhy x\ntext /bin/p\npc 0x304\nlr 0x9\nat 0x210";
    let want = "7 p: x\n    no names: /bin/p: gone\n    0x304\n    0x9 perhaps\n    0x210\n";
    assert_eq!(written(text, Err("gone"), |_| false), want);
}

#[test]
fn nothing_controls_the_terminal() {
    let text = "crash 7 a\x1b[2J\nwhy \x07b\u{9b}\ntext /\rc\npc 0x304\nlr 0x0";
    let want = "7 a?[2J: ?b?\n    no names: /?c: d?\n    0x304\n";
    assert_eq!(written(text, Err("d\n"), |_| true), want);
}

#[test]
fn a_long_name_is_cut() {
    let name = format!("x{}", "é".repeat(NAME_MAX));
    let said = written("crash 7 p\nwhy x\npc 0x4\nlr 0x0", Ok(&table(&[(0, 8, &name)])), |_| true);
    assert_eq!(said, format!("7 p: x\n    x{}...+0x4\n", "é".repeat(NAME_MAX / 2 - 1)));
}

#[test]
fn addresses_at_the_ends_do_no_harm() {
    let last = u64::MAX;
    let text =
        format!("crash 7 p\nwhy x\npc {last:#x}\nlr {last:#x}\nat 0x3\nat 0x0\nat {last:#x}");
    let want =
        format!("7 p: x\n    {last:#x}\n    {last:#x} perhaps\n    0x3\n    0x0\n    {last:#x}\n");
    assert_eq!(written(&text, Ok(&functions()), |_| true), want);
}
