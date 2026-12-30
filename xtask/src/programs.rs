//! Makes the user programs that r9 carries from those that cargo built, which keep their symbols
//! for a debugger on the host.

use crate::{Result, annotated_status, frames, llvm_tool, records};
use std::{fs, num::NonZero, path::Path, process::Command, thread};

/// Make the programs `names` of the directory `built` into what the boot archive and the card
/// hold, and return them in that order: each is checked for its frame records and stripped.
/// They are left in the directory `out` too.
pub fn ship(built: &Path, names: &[String], out: &Path, verbose: bool) -> Result<Vec<Vec<u8>>> {
    fs::create_dir_all(out)?;
    let make = |name: &String| {
        ship_one(&built.join(name), &out.join(name), verbose)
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

/// Make the program `built` into `out`, and return its bytes.
fn ship_one(built: &Path, out: &Path, verbose: bool) -> Result<Vec<u8>> {
    records::check(&frames::disassembly(built, verbose)?)?;
    let mut cmd = Command::new(llvm_tool("OBJCOPY", "llvm-objcopy"));
    cmd.arg("--strip-all").arg(built).arg(out);
    if verbose {
        println!("Executing {cmd:?}");
    }
    if !annotated_status(&mut cmd)?.success() {
        return Err("objcopy failed".into());
    }
    Ok(fs::read(out)?)
}
