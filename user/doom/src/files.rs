//! Where the game keeps its files, and how it puts a saved game in its place.
//!
//! The game writes to a file beside the old one, takes the old one away, and gives the new one its
//! name, without a look at what failed.  So `g_game.c` is compiled with these functions for C's,
//! and a game that couldn't be written leaves the old one as it is.

use alloc::{format, string::String};
use core::cell::Cell;
use core::ffi::{CStr, c_char, c_int, c_void};

use libr9::{Error, File};

/// The options that name files, up to the next option.
const FILE_OPTIONS: [&str; 2] = ["-iwad", "-file"];

/// The directory in the user's home.
const DIRS: [&str; 2] = ["lib", "lib/doom"];

unsafe extern "C" {
    fn fclose(file: *mut c_void) -> c_int;
    fn ferror(file: *mut c_void) -> c_int;
    fn remove(path: *const c_char) -> c_int;
    fn rename(old: *const c_char, new: *const c_char) -> c_int;
    fn M_StartMessage(text: *const c_char, answer: *const c_void, wants_yes: c_int);
}

/// Enter the directory of the saved games, `$home/lib/doom`, which is made if it
/// isn't there.  The files that `args` name by a path from here get their whole paths before.
pub fn enter(args: &mut [String]) -> Result<(), Error> {
    let mut value = [0; libr9::ENV_VALUE_MAX];
    let home = libr9::getenv("home", &mut value)?;
    let home = core::str::from_utf8(home).map_err(|_| "bad $home")?;
    let here = libr9::path_current()?;
    let mut dir = String::new();
    for name in DIRS {
        dir = format!("{home}/{name}");
        if libr9::path_stat(&dir).is_err() {
            File::create(&dir, libr9::OREAD, libr9::DMDIR | 0o755)?;
        }
    }
    if !libr9::chdir(&dir) {
        return Err(libr9::last_error());
    }
    let mut names_files = false;
    for arg in args {
        if arg.starts_with('-') {
            names_files = FILE_OPTIONS.contains(&&arg[..]);
        } else if names_files && !arg.starts_with(['/', '#']) {
            *arg = format!("{here}/{arg}");
        }
    }
    Ok(())
}

/// Whether the file that was closed last isn't whole.
struct Shared(Cell<bool>);

// SAFETY: a process has one thread.
unsafe impl Sync for Shared {}

static IS_BROKEN: Shared = Shared(Cell::new(false));

/// # Safety
///
/// As C's `fclose`.
#[unsafe(no_mangle)]
unsafe extern "C" fn doom_fclose(file: *mut c_void) -> c_int {
    // SAFETY: the caller's.
    let (failed, closed) = unsafe { (ferror(file) != 0, fclose(file)) };
    IS_BROKEN.0.set(failed || closed != 0);
    closed
}

/// Leave the old game, as [`doom_rename`] takes it away.
#[unsafe(no_mangle)]
extern "C" fn doom_remove(_path: *const c_char) -> c_int {
    0
}

/// Put the file that was closed last in the place of `new`, or tell the player that it can't be.
///
/// # Safety
///
/// As C's `rename`, while the game runs.
#[unsafe(no_mangle)]
unsafe extern "C" fn doom_rename(old: *const c_char, new: *const c_char) -> c_int {
    const NOT_SAVED: &CStr = c"the game could not be saved.\nis the disk full?\n\npress a key.";
    // SAFETY: the caller's, and the message stays.
    unsafe {
        if !IS_BROKEN.0.get() && rename(old, new) == 0 {
            return 0;
        }
        remove(old);
        M_StartMessage(NOT_SAVED.as_ptr(), core::ptr::null(), 0);
    }
    -1
}
