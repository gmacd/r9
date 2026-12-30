//! Makes the user programs that r9 carries from those that cargo built, which keep their symbols
//! for a debugger on the host.

use crate::lines::Call;
use crate::names::Function;
use crate::{Result, frames, lines, llvm_tool, names, output_text, records, workspace};
use debug::names::SECTION;
use std::{ffi::OsString, fs, num::NonZero, path::Path, process::Command, thread};

/// Make the programs `names` of the directory `built` into what the boot archive and the card
/// hold, and return them in that order: each is checked for its frame records, stripped, and given
/// a table of its functions' names and its calls' lines.  They are left in `out/bin` too, and the
/// tables in `out/names`.
pub fn ship(built: &Path, names: &[String], out: &Path, verbose: bool) -> Result<Vec<Vec<u8>>> {
    let (bin, tables) = (out.join("bin"), out.join("names"));
    fs::create_dir_all(&bin)?;
    fs::create_dir_all(&tables)?;
    let make = |name: &String| {
        ship_one(&built.join(name), &bin.join(name), &tables.join(name), verbose)
            .map_err(|err| format!("{name}: {err}"))
    };
    let at_once = thread::available_parallelism().map_or(1, NonZero::get);
    let mut shipped = Vec::new();
    for batch in names.chunks(at_once) {
        let made: Vec<_> = thread::scope(|scope| {
            let jobs: Vec<_> = batch.iter().map(|name| scope.spawn(move || make(name))).collect();
            jobs.into_iter().map(|job| job.join().expect("a program is made")).collect()
        });
        for program in made {
            shipped.push(program?);
        }
    }
    Ok(shipped)
}

/// Make the program `built` into `out`, with its table of names in the file `table` on the way,
/// and return its bytes.  No segment holds the table, so the kernel doesn't load it.
fn ship_one(built: &Path, out: &Path, table: &Path, verbose: bool) -> Result<Vec<u8>> {
    records::check(&frames::disassembly(built, verbose)?, &[])?;
    let (functions, calls) = write_table(built, table, verbose)?;
    let mut section = OsString::from(format!("{SECTION}="));
    section.push(table);
    let mut cmd = Command::new(llvm_tool("OBJCOPY", "llvm-objcopy"));
    cmd.arg("--strip-all").arg("--add-section").arg(section).arg(built).arg(out);
    finish(&mut cmd, out, &functions, &calls, verbose)
}

/// Make the kernel `built` into `out`, with the names of its functions in the room that it has for
/// them, and the table in the file `table` on the way.  A table that is too long is an error.
pub fn name_kernel(built: &Path, out: &Path, table: &Path, verbose: bool) -> Result<()> {
    let (functions, calls) = write_table(built, table, verbose)?;
    let mut section = OsString::from(format!("{SECTION}="));
    section.push(table);
    let mut cmd = Command::new(llvm_tool("OBJCOPY", "llvm-objcopy"));
    cmd.arg("--update-section").arg(section).arg(built).arg(out);
    finish(&mut cmd, out, &functions, &calls, verbose).map(|_| ())
}

/// Write the table of the program `built` into the file `table`, and return what it has.
fn write_table(built: &Path, table: &Path, verbose: bool) -> Result<(Vec<Function>, Vec<Call>)> {
    let functions = names::functions(built, verbose)?;
    let calls = lines::calls(&fs::read(built)?, &workspace())?;
    fs::write(table, names::table(&functions, &calls)?)?;
    Ok((functions, calls))
}

/// Have `cmd` make the program `out`, and return its bytes if its table has `functions`
/// and `calls`.
fn finish(
    cmd: &mut Command,
    out: &Path,
    functions: &[Function],
    calls: &[Call],
    verbose: bool,
) -> Result<Vec<u8>> {
    output_text(cmd, verbose)?;
    let program = fs::read(out)?;
    names::check(&program, functions, calls)?;
    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{USER_TARGET, testdir::TestDir};
    use debug::{Code, Error, Names, names_range};
    use std::ops::Range;

    /// A program with functions of generic types, two of one name, and one without a mangled name.
    const SOURCE: &str = r#"
        #![no_std]
        #![no_main]
        struct Pair<T>(T, T);
        trait Total { fn total(&self) -> u64; }
        impl Total for Pair<u64> {
            #[inline(never)]
            fn total(&self) -> u64 { put(self.0) ^ put(self.1) }
        }
        impl Total for Pair<u8> {
            #[inline(never)]
            fn total(&self) -> u64 { Pair(self.0 as u64, self.1 as u64).total() ^ 1 }
        }
        #[inline(never)]
        fn put<T: Copy>(value: T) -> T {
            unsafe { core::ptr::read_volatile(&value) }
        }
        mod first {
            #[inline(never)]
            pub fn wait() { super::put(1u32); }
        }
        #[unsafe(no_mangle)]
        extern "C" fn _start(a: u8, b: u8) -> ! {
            loop { put(Pair(a, b).total()); first::wait(); }
        }
        #[panic_handler]
        fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
    "#;

    /// A program with calls of each kind.
    const CALLS: &str = r#"
        #![no_std]
        #![no_main]
        use core::{fmt, hint::black_box};
        #[inline(never)]
        fn leaf(x: u64) -> u64 { black_box(x) }
        #[inline(always)]
        fn small(x: u64) -> u64 {
            leaf(x) ^ 2
        }
        #[inline(never)]
        fn has_small(x: u64) -> u64 {
            small(x) ^ 1
        }
        #[inline(never)]
        fn has_library(x: Option<u64>) -> u64 {
            x.map(leaf).unwrap_or(7) ^ 1
        }
        #[inline(never)]
        fn by_pointer(x: u64) -> u64 {
            black_box(leaf as fn(u64) -> u64)(x) ^ 1
        }
        struct Sink;
        impl fmt::Write for Sink {
            fn write_str(&mut self, text: &str) -> fmt::Result { black_box(text); Ok(()) }
        }
        #[unsafe(no_mangle)]
        extern "C" fn _start(x: u64) -> ! {
            loop {
                black_box(has_small(x) ^ has_library(black_box(Some(x))) ^ by_pointer(x));
                _ = fmt::write(&mut Sink, format_args!("{x} {:?}", black_box("a")));
            }
        }
        #[panic_handler]
        fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
    "#;

    /// Compile [`SOURCE`] into the directory `dir` as the program `name`, linked as r9's are.
    fn compile(dir: &Path, name: &str, frame_pointers: &str) {
        compile_source(SOURCE, dir, name, frame_pointers);
    }

    /// The same for the program `source`.
    fn compile_source(text: &str, dir: &Path, name: &str, frame_pointers: &str) {
        let source = dir.join("source.rs");
        fs::write(&source, text).unwrap();
        let script = workspace().join("user/lib/user.ld");
        let mut cmd = Command::new("rustc");
        cmd.args(["--edition=2024", "--crate-type=bin", "--crate-name", name, "--target"]);
        cmd.args([
            USER_TARGET,
            "-Cpanic=abort",
            "-Copt-level=1",
            "-Cdebuginfo=line-tables-only",
            "-Clink-args=-zmax-page-size=4096",
        ]);
        cmd.arg(format!("-Clink-args=-T{}", script.display()));
        cmd.arg(format!("-Cforce-frame-pointers={frame_pointers}"));
        cmd.arg("-o").arg(dir.join(name)).arg(source);
        output_text(&mut cmd, false).unwrap();
    }

    fn number(file: &[u8], at: usize) -> usize {
        u64::from_le_bytes(file[at..at + 8].try_into().unwrap()) as usize
    }

    /// The program headers of an ELF file, and the bytes in the file of those that are loaded.
    fn loads(file: &[u8]) -> (Vec<&[u8]>, Vec<Range<usize>>) {
        let count = usize::from(file[56]);
        let headers: Vec<_> = file[number(file, 32)..].chunks(56).take(count).collect();
        let loaded = headers.iter().filter(|header| header[..4] == [1, 0, 0, 0]);
        let ranges = loaded.map(|header| number(header, 8)..number(header, 8) + number(header, 32));
        let ranges = ranges.collect();
        (headers, ranges)
    }

    #[test]
    fn a_shipped_program_loads_the_same_and_has_the_names_that_nm_says() {
        let dir = TestDir::new("ship");
        compile(dir.path(), "made", "yes");
        let shipped = ship(dir.path(), &["made".into()], dir.path(), false).unwrap().remove(0);
        assert_eq!(shipped, fs::read(dir.path().join("bin/made")).unwrap());

        let built = fs::read(dir.path().join("made")).unwrap();
        let ((headers, ranges), (built_headers, built_ranges)) = (loads(&shipped), loads(&built));
        assert_eq!(headers, built_headers);
        assert!(!ranges.is_empty());
        for (range, built_range) in ranges.iter().zip(built_ranges) {
            assert_eq!(shipped[range.clone()], built[built_range]);
        }
        let read = |at: u64, buf: &mut [u8]| {
            buf.copy_from_slice(&shipped[at as usize..][..buf.len()]);
            Ok::<_, Error>(())
        };
        let table = names_range(read).unwrap();
        let table = table.start as usize..table.end as usize;
        assert!(ranges.iter().all(|range| range.end <= table.start || table.end <= range.start));

        let names = Names::parse(&shipped[table]).unwrap();
        let mut nm = Command::new(llvm_tool("NM", "llvm-nm"));
        nm.args(["--demangle", "--print-size"]).arg(dir.path().join("made"));
        let mut count = 0;
        for line in output_text(&mut nm, false).unwrap().lines() {
            let fields: Vec<_> = line.splitn(4, ' ').collect();
            let [start, len, "t" | "T", name] = fields[..] else { continue };
            let number = |text| u64::from_str_radix(text, 16).unwrap();
            let (start, len) = (number(start), number(len));
            for address in start..start + len {
                assert_eq!(names.find(address).unwrap().name, name);
            }
            count += 1;
        }
        assert_eq!(names.functions().count(), count);
        for name in ["_start", "made::first::wait", "made::put::<u64>"] {
            assert!(names.functions().any(|function| function.name == name), "{name}");
        }

        let code = Code::find(read).unwrap();
        let mut objdump = Command::new(llvm_tool("OBJDUMP", "llvm-objdump"));
        objdump.args(["-d", "--no-show-raw-insn"]).arg(dir.path().join("made"));
        let mut calls = 0;
        for line in output_text(&mut objdump, false).unwrap().lines() {
            let Some((address, instruction)) = line.split_once(": ") else { continue };
            let Ok(address) = u64::from_str_radix(address.trim(), 16) else { continue };
            let is_call = matches!(instruction.split_whitespace().next(), Some("bl" | "blr"));
            assert_eq!(code.follows_call(address + 4, read), is_call, "{line}");
            calls += usize::from(is_call);
        }
        assert!(calls > 0);
        let has_symbols = |file: &[u8]| file.windows(8).any(|text| text == b".symtab\0");
        assert!(has_symbols(&built) && !has_symbols(&shipped));
    }

    /// The place of a call is in the function that has it, whatever the compiler put into that, and
    /// a function of the library has none.
    #[test]
    fn each_call_is_in_the_line_that_makes_it() {
        let dir = TestDir::new("ship-lines");
        compile_source(CALLS, dir.path(), "made", "yes");
        let made = dir.path().join("made");
        let functions = names::functions(&made, false).unwrap();
        let calls = lines::calls(&fs::read(&made).unwrap(), dir.path()).unwrap();
        let table = names::table(&functions, &calls).unwrap();
        let names = Names::parse(&table).unwrap();
        let places = |name: &str| -> Vec<_> {
            let is_in = |address| names.find(address).is_some_and(|found| found.name == name);
            let own = calls.iter().map(|call| call.address).filter(|&address| is_in(address));
            own.map(|address| names.line(address).map(|line| (line.file, line.line))).collect()
        };
        for (name, text) in [
            ("made::has_small", "small(x) ^ 1"),
            ("made::has_library", "x.map(leaf)"),
            ("made::by_pointer", "black_box(leaf as"),
        ] {
            let line = CALLS.lines().position(|line| line.contains(text)).unwrap() as u32 + 1;
            assert_eq!(places(name), [Some(("source.rs", line))], "{name}");
        }
        let library = places("core::fmt::write");
        assert!(!library.is_empty() && library.iter().all(|place| place.is_none()), "{library:?}");
        ship(dir.path(), &["made".into()], dir.path(), false).unwrap();
    }

    #[test]
    fn programs_are_shipped_in_the_order_of_their_names() {
        let dir = TestDir::new("ship-order");
        let names = ["b", "a", "c"].map(String::from);
        for name in &names {
            compile(dir.path(), name, "yes");
        }
        let shipped = ship(dir.path(), &names, dir.path(), false).unwrap();
        assert!(shipped[0] != shipped[1] && shipped[1] != shipped[2]);
        for (name, program) in names.iter().zip(shipped) {
            assert_eq!(program, fs::read(dir.path().join("bin").join(name)).unwrap());
        }
    }

    #[test]
    fn a_program_without_its_table_is_not_shipped() {
        let dir = TestDir::new("ship-bare");
        compile(dir.path(), "made", "yes");
        let made = dir.path().join("made");
        let functions = names::functions(&made, false).unwrap();
        let said = finish(&mut Command::new("true"), &made, &functions, &[], false).unwrap_err();
        assert_eq!(said.to_string(), Error::NoNames.as_str());
    }

    #[test]
    fn a_program_without_frame_pointers_is_not_shipped() {
        let dir = TestDir::new("ship-hidden");
        compile(dir.path(), "made", "no");
        let said = ship(dir.path(), &["made".into()], dir.path(), false).unwrap_err().to_string();
        assert!(said.starts_with("made: functions that hide their callers"), "{said}");
    }
}
