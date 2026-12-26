//! The board's debug console, on a serial device.

use std::{
    fs::{self, File, OpenOptions},
    os::unix::fs::FileTypeExt,
    path::Path,
    process::Command,
};

const STTY_DEVICE: &str = if cfg!(target_os = "macos") { "-f" } else { "-F" };

const STTY_SETTINGS: [&str; 8] =
    ["115200", "raw", "-echo", "cs8", "-parenb", "-cstopb", "clocal", "-crtscts"];

/// Checks that `path` can be a serial device, without opening it.
pub fn check(path: &Path) -> Result<(), String> {
    let metadata = fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if metadata.file_type().is_char_device() {
        Ok(())
    } else {
        Err(format!("{}: not a serial device", path.display()))
    }
}

/// Opens a serial device at 115200 baud, 8N1, with no flow control.
///
/// The device is opened before it is configured because its settings can be
/// lost when nothing has it open.
pub fn open(path: &Path) -> Result<File, String> {
    check(path)?;
    let device = OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let output = Command::new("stty")
        .arg(STTY_DEVICE)
        .arg(path)
        .args(STTY_SETTINGS)
        .output()
        .map_err(|e| format!("stty: {e}"))?;
    if output.status.success() {
        Ok(device)
    } else {
        let reason = String::from_utf8_lossy(&output.stderr);
        Err(format!("cannot configure {}: {}", path.display(), reason.trim()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;

    #[test]
    fn only_serial_devices_open() {
        let dir = TestDir::new("uart");
        let file = dir.path().join("file");
        fs::write(&file, "").unwrap();
        for path in [&file, dir.path(), &dir.path().join("missing")] {
            assert!(open(path).is_err(), "{}", path.display());
        }
        assert!(check(Path::new("/dev/null")).is_ok());
        assert!(open(Path::new("/dev/null")).unwrap_err().starts_with("cannot configure"));
    }
}
