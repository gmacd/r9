//! Temporary directories for tests.

use std::{env, fs, path::Path, path::PathBuf, process};

/// A new directory with a canonical path, removed when dropped.
pub struct TestDir(PathBuf);

impl TestDir {
    /// `name` must be unique among the tests.
    pub fn new(name: &str) -> Self {
        let path = env::temp_dir().join(format!("r9-xtask-{}-{name}", process::id()));
        fs::create_dir(&path).unwrap();
        Self(fs::canonicalize(path).unwrap())
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
