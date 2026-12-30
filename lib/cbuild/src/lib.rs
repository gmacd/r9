//! Compiles the C files of a user program with clang, from the program's build script.  They
//! are linked with its Rust code, which calls them, and with `user/libc`.
//!
//! The environment variable `CLANG` names another clang than the one in the path.

use std::env;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

/// What every file is compiled with: code for a program that is linked at a fixed address and
/// has no host's headers, no unwinding and no checks that call a library.
const FLAGS: &[&str] = &[
    "--target=aarch64-unknown-none",
    "-std=gnu11",
    "-O2",
    "-ffreestanding",
    "-nostdlibinc",
    "-fno-pic",
    "-fno-stack-protector",
    "-fno-asynchronous-unwind-tables",
    "-fno-omit-frame-pointer",
    "-mno-omit-leaf-frame-pointer",
    "-ffunction-sections",
    "-fdata-sections",
    "-gline-tables-only",
];

/// The flags for our own C, which has no warnings.
pub const STRICT: &[&str] = &["-Wall", "-Wextra", "-Werror"];

/// The objects made by this build script, so that each has a name of its own.
static MADE: AtomicUsize = AtomicUsize::new(0);

/// Compile `sources`, with `flags` and the headers of the directories `includes`, and have cargo
/// link them.  A change in the directories of the sources or in `includes` compiles them again.
/// A failure ends the build script with a message.
pub fn compile(sources: &[PathBuf], includes: &[PathBuf], flags: &[&str]) {
    println!("cargo:rerun-if-env-changed=CLANG");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("none") {
        return;
    }
    let clang = env::var_os("CLANG").unwrap_or_else(|| "clang".into());
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("a build script has OUT_DIR"));
    let homes = sources.iter().filter_map(|source| source.parent());
    for path in includes.iter().map(PathBuf::as_path).chain(homes) {
        println!("cargo:rerun-if-changed={}", path.display());
    }
    let jobs = env::var("NUM_JOBS").ok().and_then(|n| n.parse().ok()).unwrap_or(1).max(1);
    let objects: Vec<_> = sources
        .iter()
        .map(|_| out.join(format!("{}.o", MADE.fetch_add(1, Ordering::Relaxed))))
        .collect();
    let mut work: Vec<_> = sources.iter().zip(&objects).collect();
    while !work.is_empty() {
        let batch = work.split_off(work.len().saturating_sub(jobs));
        let running: Vec<_> = batch
            .into_iter()
            .map(|(source, object)| (source, start(&clang, source, object, includes, flags)))
            .collect();
        for (source, mut child) in running {
            let status = child.wait().expect("clang can be waited for");
            assert!(status.success(), "clang failed on {}", source.display());
        }
    }
    for object in &objects {
        println!("cargo:rustc-link-arg-bins={}", object.display());
    }
}

fn start(
    clang: &OsStr,
    source: &Path,
    object: &Path,
    includes: &[PathBuf],
    flags: &[&str],
) -> std::process::Child {
    let mut command = Command::new(clang);
    command.args(FLAGS).args(flags);
    for dir in includes {
        command.arg("-isystem").arg(dir);
    }
    command.arg("-c").arg(source).arg("-o").arg(object).stdin(Stdio::null());
    command.spawn().unwrap_or_else(|err| {
        panic!(
            "{}: {err}: r9's C programs need clang: install it, or name it in CLANG",
            clang.display()
        )
    })
}
