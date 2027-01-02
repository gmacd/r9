//! Fetches and builds Doom, for `--doom`.  Its C is under the GPL, so it is kept out of the
//! repository, in `target/doom`, and a kernel that has it must not be given away without it.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A repository of which one commit is used.
struct Repository {
    name: &'static str,
    url: &'static str,
    commit: &'static str,
}

/// The game.  Its music, Chocolate Doom's, is in the r9-doom repo's `music` tree, so no other
/// repository is fetched.
const REPOSITORIES: [Repository; 1] = [
    Repository {
        name: "doomgeneric",
        url: "https://github.com/gmacd/r9-doom",
        // This must become the r9-doom commit that carries the music tree, once that is pushed;
        // until then the music is only in the local clone of the repo.
        commit: "e257a09527062bfb986b6e5e0780839b6cbd5b71",
    },
];

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// The directory of the repositories, fetched if they aren't there yet.
pub fn source(workspace: &Path) -> Result<PathBuf> {
    let home = workspace.join("target/doom");
    for repository in &REPOSITORIES {
        fetch(&home, repository)?;
    }
    Ok(home)
}

/// Make sure that `home` has `repository` at its commit.
fn fetch(home: &Path, &Repository { name, url, commit }: &Repository) -> Result<()> {
    let dir = home.join(name);
    if !dir.exists() {
        // It gets its name when it is whole.
        let part = home.join("part");
        if part.exists() {
            fs::remove_dir_all(&part)?;
        }
        fs::create_dir_all(&part)?;
        println!("Fetching {url} at {commit}");
        git(&part, &["init", "--quiet"])?;
        git(&part, &["fetch", "--quiet", "--depth", "1", url, commit])?;
        git(&part, &["checkout", "--quiet", "--detach", commit])?;
        fs::rename(&part, &dir)?;
    }
    let is_ours = git(&dir, &["rev-parse", "--verify", "--quiet", "HEAD"])
        .is_ok_and(|head| head == commit)
        && git(&dir, &["status", "--porcelain"]).is_ok_and(|changes| changes.is_empty());
    if !is_ours {
        let why = "it isn't what was fetched, or of another version: remove it to fetch it again";
        return Err(format!("{}: {why}", dir.display()).into());
    }
    Ok(())
}

/// What git takes from the environment before what it is told, as in a hook of another
/// repository.
const GIT_VARIABLES: [&str; 6] = [
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_COMMON_DIR",
    "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
];

/// Run git on the repository in `dir`, and return what it prints.
fn git(dir: &Path, args: &[&str]) -> Result<String> {
    let mut cmd = Command::new("git");
    for name in GIT_VARIABLES {
        cmd.env_remove(name);
    }
    cmd.args(["-c", "core.hooksPath=/dev/null"]);
    cmd.arg("--git-dir").arg(dir.join(".git")).arg("--work-tree").arg(dir).args(args);
    let out = cmd.current_dir(dir).output().map_err(|err| format!("git: {err}"))?;
    if !out.status.success() {
        let why = String::from_utf8_lossy(&out.stderr);
        return Err(format!("git {}: {}", args[0], why.trim()).into());
    }
    Ok(String::from_utf8(out.stdout)?.trim().to_string())
}

/// The game at `path`: its name in lower case, by which Doom knows it, and its bytes.
pub fn game(path: &Path) -> Result<(String, Vec<u8>)> {
    let name = path.file_name().and_then(|name| name.to_str()).map(str::to_lowercase);
    let name = name.filter(|name| name.ends_with(".wad"));
    let name = name.ok_or_else(|| format!("{}: its name must end in .wad", path.display()))?;
    let data = fs::read(path).map_err(|err| format!("{}: {err}", path.display()))?;
    if !data.starts_with(b"IWAD") {
        return Err(format!("{}: not the data of a game", path.display()).into());
    }
    Ok((name, data))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;

    #[test]
    fn a_game_is_known_by_its_name_and_its_start() {
        let dir = TestDir::new("doom-game");
        let write = |name: &str, bytes: &[u8]| {
            let path = dir.path().join(name);
            fs::write(&path, bytes).unwrap();
            path
        };
        let good = game(&write("DOOM1.WAD", b"IWAD1234")).unwrap();
        assert_eq!(good, ("doom1.wad".to_string(), b"IWAD1234".to_vec()));
        assert!(game(&write("other.wad", b"PWAD1234")).is_err());
        assert!(game(&write("doom1.zip", b"IWAD")).is_err());
        assert!(game(&dir.path().join("none.wad")).is_err());
    }
}
