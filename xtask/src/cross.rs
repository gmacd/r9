//! Running the tests of the aarch64 crate on a host of another architecture.
//!
//! That crate builds for its own architecture only, so elsewhere its tests need a linker for
//! aarch64 Linux, and QEMU's user mode emulation to run them.  Both exist for Linux hosts.

use crate::Result;

/// What cargo is to do for these tests.
pub const TEST_ARGS: [&str; 6] =
    ["test", "--package", "aarch64", "--bins", "--target", "aarch64-unknown-linux-gnu"];

/// How a host runs the aarch64 crate's tests.
#[derive(Debug, PartialEq)]
pub enum Need {
    /// As its own architecture's, so nothing more is needed.
    Native,
    Emulated,
    Impossible,
}

pub fn needed(arch: &str, os: &str) -> Need {
    match (arch, os) {
        ("aarch64", _) => Need::Native,
        (_, "linux") => Need::Emulated,
        _ => Need::Impossible,
    }
}

/// A tool, the variable by which cargo takes it, and what cargo is to run.
struct Tool {
    program: &'static str,
    var: &'static str,
    command: &'static str,
}

const TOOLS: [Tool; 2] = [
    Tool {
        program: "aarch64-linux-gnu-gcc",
        var: "CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER",
        command: "aarch64-linux-gnu-gcc",
    },
    Tool {
        program: "qemu-aarch64",
        var: "CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER",
        command: "qemu-aarch64 -L /usr/aarch64-linux-gnu",
    },
];

/// The variables that cargo needs to test for aarch64 on this host.  One that `is_set` in
/// the environment is left alone, and its tool isn't needed.  The others win over what a
/// cargo config file says.  Fails when a tool isn't installed, so that the tests are never
/// skipped silently.
pub fn environment(
    is_set: impl Fn(&str) -> bool,
    is_installed: impl Fn(&str) -> bool,
) -> Result<Vec<(&'static str, &'static str)>> {
    let needed = || TOOLS.iter().filter(|tool| !is_set(tool.var));
    let missing = needed().filter(|tool| !is_installed(tool.program)).collect::<Vec<_>>();
    if !missing.is_empty() {
        let names = |name: fn(&Tool) -> &'static str| {
            missing.iter().map(|tool| name(tool)).collect::<Vec<_>>().join(" and ")
        };
        return Err(format!(
            "the aarch64 crate's tests need {}: on Debian or Ubuntu run \
             `sudo apt install gcc-aarch64-linux-gnu libc6-dev-arm64-cross qemu-user`, \
             elsewhere set {}",
            names(|tool| tool.program),
            names(|tool| tool.var)
        )
        .into());
    }
    Ok(needed().map(|tool| (tool.var, tool.command)).collect())
}

/// Whether `program` is in a directory of `path`, which is what PATH has.
pub fn is_in_path(path: &std::ffi::OsStr, program: &str) -> bool {
    std::env::split_paths(path).any(|dir| dir.join(program).is_file())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;

    #[test]
    fn only_a_linux_host_emulates() {
        assert_eq!(needed("x86_64", "linux"), Need::Emulated);
        assert_eq!(needed("riscv64", "linux"), Need::Emulated);
        assert_eq!(needed("aarch64", "linux"), Need::Native);
        assert_eq!(needed("aarch64", "macos"), Need::Native);
        assert_eq!(needed("x86_64", "macos"), Need::Impossible);
    }

    #[test]
    fn both_tools_are_given_to_cargo() {
        let vars = environment(|_| false, |_| true).unwrap();
        assert_eq!(
            vars,
            [
                ("CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER", "aarch64-linux-gnu-gcc"),
                (
                    "CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER",
                    "qemu-aarch64 -L /usr/aarch64-linux-gnu"
                ),
            ]
        );
    }

    #[test]
    fn a_missing_tool_is_an_error_that_names_it() {
        let error = |has: &[&str]| {
            environment(|_| false, |name| has.contains(&name)).unwrap_err().to_string()
        };
        assert!(error(&[]).contains("need aarch64-linux-gnu-gcc and qemu-aarch64:"));
        assert!(error(&["aarch64-linux-gnu-gcc"]).contains("need qemu-aarch64:"));
        let no_linker = error(&["qemu-aarch64"]);
        assert!(no_linker.contains("need aarch64-linux-gnu-gcc:"));
        assert!(no_linker.ends_with("set CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER"));
    }

    #[test]
    fn what_the_user_has_set_stays() {
        let runner = "CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER";
        let vars = environment(|var| var == runner, |name| name != "qemu-aarch64").unwrap();
        assert_eq!(
            vars,
            [("CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER", "aarch64-linux-gnu-gcc")]
        );
        assert!(environment(|_| true, |_| false).unwrap().is_empty());
    }

    #[test]
    fn a_program_is_looked_for_in_every_directory() {
        let [empty, full] = ["cross-empty", "cross-full"].map(TestDir::new);
        std::fs::write(full.path().join("tool"), "").unwrap();
        let path = std::env::join_paths([empty.path(), full.path()]).unwrap();
        assert!(is_in_path(&path, "tool"));
        assert!(!is_in_path(&path, "other"));
        assert!(!is_in_path(empty.path().as_os_str(), "tool"));
    }
}
