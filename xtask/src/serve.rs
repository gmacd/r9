//! Serves a netboot directory to a board.

use crate::{
    Result,
    tftp::{self, Filter, Network, Server},
};
use std::{
    env, fs,
    net::Ipv4Addr,
    path::{Path, PathBuf},
    sync::Arc,
};

/// The arguments of the `netboot` subcommand that concern serving.
pub fn args() -> [clap::Arg; 2] {
    [
        clap::arg!(--serve <network> "Serve the directory by TFTP, as this address/prefix length")
            .value_parser(clap::value_parser!(Network)),
        clap::arg!(--client <ipv4> "Serve only this address")
            .value_parser(clap::value_parser!(Ipv4Addr))
            .requires("serve"),
    ]
}

/// Serves a directory until interrupted.
pub struct ServeStep {
    network: Network,
    filter: Filter,
}

impl ServeStep {
    /// Returns `None` if serving was not asked for.
    pub fn new(matches: &clap::ArgMatches) -> Result<Option<Self>> {
        let Some(&network) = matches.get_one::<Network>("serve") else { return Ok(None) };
        let filter = Filter::new(network, matches.get_one("client").copied())?;
        Ok(Some(Self { network, filter }))
    }

    /// Serves `root`, which must have passed [`check_root`].
    pub fn run(self, root: PathBuf) -> Result<()> {
        let log = Arc::new(|line: &str| println!("tftp: {line}"));
        let address = self.network.host();
        let server = Server::bind(address, tftp::PORT, self.filter, root, log)?;
        println!("tftp: serving as {address}, press Ctrl-C to stop");
        Err(format!("the TFTP server stopped: {}", server.run()).into())
    }
}

/// The canonical form of a directory that may be served.  The root directory,
/// the home directory and the directories above it are refused.
pub fn check_root(dir: &Path) -> Result<PathBuf> {
    let root = fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    if !root.is_dir() {
        return Err(format!("{}: not a directory", dir.display()).into());
    }
    let home = env::home_dir().and_then(|home| fs::canonicalize(home).ok());
    if root.parent().is_none() || home.is_some_and(|home| home.starts_with(&root)) {
        return Err(
            format!("refusing to serve {}: use a directory of its own", dir.display()).into()
        );
    }
    Ok(root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;
    use std::os::unix::fs::symlink;

    #[test]
    fn check_root_refuses_broad_directories() {
        let dir = TestDir::new("root");
        assert_eq!(check_root(dir.path()).unwrap(), dir.path());
        let home = env::home_dir().unwrap();
        symlink("/", dir.path().join("link")).unwrap();
        fs::write(dir.path().join("file"), "").unwrap();
        for bad in [
            Path::new("/"),
            &home,
            home.parent().unwrap(),
            &dir.path().join("link"),
            &dir.path().join("file"),
            &dir.path().join("missing"),
        ] {
            assert!(check_root(bad).is_err(), "{}", bad.display());
        }
    }
}
