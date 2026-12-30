//! Writes the table of names that a program carries, whose format `lib/debug` defines, from the
//! symbol table that the linker made.  `llvm-nm` reads that and demangles the names.

use crate::{Result, llvm_tool, output_text};
use debug::names::{ENTRY_LEN, HEADER_LEN, LEN_MAX, MAGIC, SUMMED, checksum};
use debug::{Error, Names, names_range};
use std::{collections::HashMap, path::Path, process::Command};

/// A function of a program: its first address, its length in bytes and its name.
#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    start: u64,
    len: u64,
    name: String,
}

/// The functions of the ELF file `elf`, in the order of their addresses.
pub fn functions(elf: &Path, verbose: bool) -> Result<Vec<Function>> {
    let mut cmd = Command::new(llvm_tool("NM", "llvm-nm"));
    cmd.args(["--demangle", "--defined-only", "--format=sysv"]).arg(elf);
    parse(&output_text(&mut cmd, verbose)?)
}

/// The functions in `text`, the lines of `llvm-nm` in the format of System V.  Of several at one
/// address it takes the longest, and of these the first by name.  A function without a length, or
/// one that goes on into the next, is an error.
fn parse(text: &str) -> Result<Vec<Function>> {
    let mut functions = Vec::new();
    for line in text.lines() {
        let mut fields = line.rsplitn(7, '|').map(str::trim);
        let (Some(_), Some(_), Some(len), Some("FUNC"), Some(_), Some(start), Some(name)) = (
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
        ) else {
            continue;
        };
        let number = |text| u64::from_str_radix(text, 16).map_err(|err| format!("{line}: {err}"));
        let function = Function { start: number(start)?, len: number(len)?, name: plain(name) };
        if function.len == 0 {
            return Err(format!("{name}: a function without a length").into());
        }
        functions.push(function);
    }
    functions.sort_by(|a, b| (a.start, b.len, &a.name).cmp(&(b.start, a.len, &b.name)));
    functions.dedup_by_key(|function| function.start);
    for pair in functions.windows(2) {
        if pair[1].start - pair[0].start < pair[0].len {
            return Err(format!("{} goes on into {}", pair[0].name, pair[1].name).into());
        }
    }
    Ok(functions)
}

/// The name without the suffix that LLVM gives a function it has made visible to other modules.
fn plain(name: &str) -> String {
    name.split(" (.llvm.").next().unwrap_or(name).to_string()
}

/// The table of `functions`, which are in the order of their addresses.
pub fn table(functions: &[Function]) -> Result<Vec<u8>> {
    let base = functions.first().map_or(0, |function| function.start);
    let mut entries = Vec::with_capacity(functions.len() * ENTRY_LEN);
    let mut names = Vec::new();
    let mut places = HashMap::new();
    for Function { start, len, name } in functions {
        if name.is_empty() || name.contains('\0') {
            return Err(format!("a bad name at {start:#x}: {name:?}").into());
        }
        let place = *places.entry(name).or_insert_with(|| {
            let place = names.len();
            names.extend_from_slice(name.as_bytes());
            names.push(0);
            place as u64
        });
        for number in [start - base, *len, place] {
            let number = u32::try_from(number).map_err(|_| format!("{name}: too far"))?;
            entries.extend(number.to_le_bytes());
        }
    }
    let mut table = Vec::with_capacity(HEADER_LEN + entries.len() + names.len());
    table.extend(MAGIC.to_le_bytes());
    table.extend([0; 4]);
    table.extend(base.to_le_bytes());
    table.extend(u32::try_from(functions.len())?.to_le_bytes());
    table.extend(u32::try_from(names.len())?.to_le_bytes());
    table.extend(entries);
    table.extend(names);
    if table.len() > LEN_MAX {
        return Err(format!("a table of {} bytes is too long", table.len()).into());
    }
    let sum = checksum(&table[SUMMED..]);
    table[4..SUMMED].copy_from_slice(&sum.to_le_bytes());
    Ok(table)
}

/// Fail unless the program `file`, read as r9 reads it, has a table with just `functions`, and
/// finds each by its first address and its last.
pub fn check(file: &[u8], functions: &[Function]) -> Result<()> {
    let range = names_range(|at, buf| {
        let from = usize::try_from(at).ok().and_then(|at| file.get(at..)?.get(..buf.len()));
        buf.copy_from_slice(from.ok_or(Error::NotElf)?);
        Ok(())
    })
    .map_err(|err: Error| err.to_string())?;
    let table = file.get(range.start as usize..range.end as usize).ok_or("the table is cut off")?;
    let names = Names::parse(table).map_err(|err| err.to_string())?;
    if names.functions().count() != functions.len() {
        return Err("the table has other functions".into());
    }
    for Function { start, len, name } in functions {
        for address in [*start, start + len - 1] {
            let found = names.find(address).map(|function| (function.start, function.name));
            if found != Some((*start, name)) {
                return Err(format!("{address:#x} is in {name}, not in {found:?}").into());
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const LINES: &str = "

Symbols from user/target/some/prog:

Name                  Value           Class        Type         Size             Line  Section
$x                  |0000000000010000|   t  |            NOTYPE|0000000000000000|     |.text
main                |0000000000010020|   T  |              FUNC|0000000000000010|     |.text
<a::B as c::D>::e::<{closure#0}> (.llvm.123)|0000000000010000|   t  |              FUNC|000000000000001c|     |.text
a::either::<|x| y>  |0000000000010030|   t  |              FUNC|0000000000000004|     |.text
main                |0000000000010040|   t  |              FUNC|0000000000000008|     |.text
short               |0000000000010040|   t  |              FUNC|0000000000000004|     |.text
other               |0000000000010040|   t  |              FUNC|0000000000000008|     |.text
a::DATA             |0000000000053000|   R  |            OBJECT|0000000000000008|     |.rodata
";

    fn function(start: u64, len: u64, name: &str) -> Function {
        Function { start, len, name: name.into() }
    }

    #[test]
    fn the_functions_are_read_and_put_in_order() {
        let want = [
            function(0x10000, 0x1c, "<a::B as c::D>::e::<{closure#0}>"),
            function(0x10020, 0x10, "main"),
            function(0x10030, 4, "a::either::<|x| y>"),
            function(0x10040, 8, "main"),
        ];
        assert_eq!(parse(LINES).unwrap(), want);
    }

    #[test]
    fn a_function_without_an_end_is_an_error() {
        assert!(parse(&LINES.replace("000000000000001c", "0000000000000000")).is_err());
        assert!(parse(&LINES.replace("000000000000001c", "0000000000000021")).is_err());
        assert!(parse(&LINES.replace("000000000000001c", "0000000000000020")).is_ok());
        assert!(parse(&LINES.replace("000000000000001c", "what")).is_err());
    }

    #[test]
    fn a_table_is_read_as_it_was_written() {
        let functions = parse(LINES).unwrap();
        let bytes = table(&functions).unwrap();
        let names = Names::parse(&bytes).unwrap();
        let found: Vec<_> = names
            .functions()
            .map(|found| function(found.start, found.len.into(), found.name))
            .collect();
        assert_eq!(found, functions);
        let text = String::from_utf8_lossy(&bytes);
        assert_eq!(text.matches("main\0").count(), 1);
        assert_eq!(Names::parse(&table(&[]).unwrap()).unwrap().functions().count(), 0);
    }

    #[test]
    fn what_a_table_cannot_hold_is_an_error() {
        assert!(table(&[function(0, 1 << 32, "a")]).is_err());
        assert!(table(&[function(0, 1, "a"), function(1 << 32, 1, "b")]).is_err());
        assert!(table(&[function(0, 1, "")]).is_err());
        assert!(table(&[function(0, 1, "a\0b")]).is_err());
        assert!(table(&[function(0, 1, &"a".repeat(LEN_MAX))]).is_err());
    }
}
