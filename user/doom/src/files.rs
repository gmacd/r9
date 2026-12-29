//! Where the game keeps its files, and how it puts a saved game in its place.
//!
//! The game writes to a file beside the old one, takes the old one away, and gives the new one its
//! name, without a look at what failed, and ends if it can't make the file.  So `g_game.c` is
//! compiled with these functions for C's.  A game that can't be saved goes on, and the old one
//! stays as it is.

use alloc::{format, string::String};
use core::ffi::{CStr, c_char, c_int, c_void};
use core::sync::atomic::{AtomicBool, Ordering::Relaxed};

use doomport::args;
use libr9::{Error, File};

/// The directory in the user's home.
const DIRS: [&str; 2] = ["lib", "lib/doom"];

/// How many saved games the game's menu has.
const SLOTS: u32 = 6;

unsafe extern "C" {
    fn fopen(path: *const c_char, mode: *const c_char) -> *mut c_void;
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
    args::name_wholly(args, &here, |path| libr9::path_stat(path).is_ok());
    Ok(())
}

/// The file of a saved game, from the directory of [`enter`].
fn saved(slot: u32) -> String {
    format!(".savegame/doomsav{slot}.dsg")
}

/// Get back the old games whose places were being taken when the machine stopped.
pub fn recover() {
    for slot in 0..SLOTS {
        let path = saved(slot);
        if let Err(err) = libr9::finish_replace(&path) {
            libr9::report(&path, err);
        }
    }
}

/// End if `args` ask for a saved game that isn't there: the game would go on without a level.
pub fn check_load(args: &[String]) {
    let Some(slot) = args::value(args, "-loadgame").and_then(|slot| slot.parse().ok()) else {
        return;
    };
    let path = saved(slot);
    if let Err(err) = libr9::path_stat(&path) {
        libr9::fail(&path, err);
    }
}

/// Whether the file that was closed last isn't whole.
static IS_BROKEN: AtomicBool = AtomicBool::new(false);

/// Whether the game that is being saved has no file.
static HAS_NO_FILE: AtomicBool = AtomicBool::new(false);

/// C's `fopen`, but what is written to a file that can't be made goes nowhere.
///
/// # Safety
///
/// As C's `fopen`.
#[unsafe(no_mangle)]
unsafe extern "C" fn doom_fopen(path: *const c_char, mode: *const c_char) -> *mut c_void {
    // SAFETY: the caller's.
    let (file, is_read) = unsafe { (fopen(path, mode), *mode.cast::<u8>() == b'r') };
    if is_read {
        return file;
    }
    HAS_NO_FILE.store(file.is_null(), Relaxed);
    if !file.is_null() {
        return file;
    }
    // SAFETY: both are C strings.
    unsafe { fopen(c"/dev/null".as_ptr(), mode) }
}

/// # Safety
///
/// As C's `fclose`.
#[unsafe(no_mangle)]
unsafe extern "C" fn doom_fclose(file: *mut c_void) -> c_int {
    // SAFETY: the caller's.
    let (failed, closed) = unsafe { (ferror(file) != 0, fclose(file)) };
    IS_BROKEN.store(failed || closed != 0, Relaxed);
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
    const NO_FILE: &CStr =
        c"the game could not be saved.\nthere is no place for it on a disk.\n\npress a key.";
    const NOT_WHOLE: &CStr = c"the game could not be saved.\nis the disk full?\n\npress a key.";
    const NOT_PLACED: &CStr =
        c"the game could not be saved.\nit is in the file temp.dsg.\n\npress a key.";
    let message = if HAS_NO_FILE.load(Relaxed) {
        NO_FILE
    } else if IS_BROKEN.load(Relaxed) {
        // SAFETY: the caller's.
        unsafe { remove(old) };
        NOT_WHOLE
    } else {
        // SAFETY: the caller's.
        if unsafe { rename(old, new) } == 0 {
            return 0;
        }
        NOT_PLACED
    };
    // SAFETY: the message stays, and the game runs.
    unsafe { M_StartMessage(message.as_ptr(), core::ptr::null(), 0) };
    -1
}
