//! Becoming another user, with nothing left of who the process was.

use alloc::format;
use alloc::string::String;

use command::namespace::{How, Step, parse};

use crate::{
    Error, File, MAFTER, MBEFORE, MCREATE, MREPL, ORDWR, OREAD, RFCENVG, RFCNAMEG, RFFDG,
    change_groups, eprintln, open_post, own_user, path_bind, path_chdir, path_current, path_mount,
    path_unmount, putenv, server,
};

/// How a name space is made, unless a program is told otherwise.  It is in the boot archive by its
/// own place there, as anything may be bound to other names.
pub const NAMESPACE: &str = "/boot/lib/namespace";

/// The most bytes of such a file, and how deep files can name others.
const LINES_MAX: usize = 64 * 1024;
const DEPTH: usize = 4;

/// The first descriptor that isn't kept.
const FIRST_CLOSED: u64 = 3;

/// Have this process be `user`, whose home is `home`, with a name space by the lines of `file`.  Only
/// descriptors 0 to 2 and the note group stay.  It goes back to its directory if there is one of that
/// name and the lines go nowhere else, and otherwise to `/`.
///
/// A line that fails is passed over, and said only if `is_told`, so that one file serves machines that
/// lack some of the servers; one that means nothing is always said.  An error comes
/// with what it is of.  After one the process may be anything between the two users, and must end.
pub fn become_user<'a>(
    user: &'a str,
    home: &str,
    file: &'a str,
    is_told: bool,
) -> Result<(), (&'a str, Error)> {
    let lines = read_lines(file).map_err(|err| (file, err))?;
    let dir = path_current();
    leave(user, home).map_err(|err| (user, err))?;
    follow(file, &lines, 1, is_told);
    let has_moved = path_current().is_ok_and(|now| now != "/");
    if !has_moved && let Ok(dir) = dir {
        let _ = path_chdir(&dir);
    }
    Ok(())
}

/// Give up all that isn't for `user`, and then be that user.
fn leave(user: &str, home: &str) -> Result<(), Error> {
    change_groups(RFFDG | RFCNAMEG | RFCENVG)?;
    server::close_from(FIRST_CLOSED);
    path_chdir("/")?;
    let variables =
        [("user", user), ("home", home), ("path", "/bin\x01."), ("service", "terminal")];
    for (name, value) in variables {
        putenv(name, value.as_bytes())?;
    }
    File::open("/dev/user", ORDWR)?.write(user.as_bytes())?;
    if own_user()? == user { Ok(()) } else { Err("another user".into()) }
}

/// The text of `file`.
fn read_lines(file: &str) -> Result<String, Error> {
    let open = File::open(file, OREAD)?;
    let mut text = alloc::vec![0; LINES_MAX];
    let mut len = 0;
    while let more @ 1.. = open.read(&mut text[len..])? {
        len += more;
    }
    if len == LINES_MAX {
        return Err("file too long".into());
    }
    text.truncate(len);
    String::from_utf8(text).map_err(|_| "not text".into())
}

/// Do the lines of `file`, whose text is `lines`, as the file number `depth` of those that wait for
/// each other.
fn follow(file: &str, lines: &str, depth: usize, is_told: bool) {
    for (number, line) in (1..).zip(lines.lines()) {
        let say = |what: &str| eprintln!("{file}:{number}: {what}");
        match parse(line, first_element) {
            Ok(None) => {}
            Ok(Some(Step::Read(_))) if depth == DEPTH => say("too many files in each other"),
            Ok(Some(Step::Read(other))) => match read_lines(&other) {
                Ok(lines) => follow(&other, &lines, depth + 1, is_told),
                Err(err) if is_told => say(&format!("{other}: {err}")),
                Err(_) => {}
            },
            Ok(Some(step)) => {
                if let Err(err) = take(step)
                    && is_told
                {
                    say(err.as_str())
                }
            }
            Err(err) => say(err),
        }
    }
}

/// Do one line.  A server is only used if [`open_post`] trusts it.
fn take(step: Step) -> Result<(), Error> {
    match step {
        Step::Bind { how, new, old } => path_bind(&new, &old, flags(how)),
        Step::Mount { how, server, old, spec } => {
            path_mount(&open_post(&server)?, &old, flags(how), spec.as_deref())
        }
        Step::Unmount { new, old } => path_unmount(new.as_deref(), &old),
        Step::Cd(dir) => path_chdir(&dir),
        Step::Clear => change_groups(RFCNAMEG),
        Step::Read(_) => Ok(()),
    }
}

fn flags(how: How) -> u64 {
    let flag = |is_set, flag| if is_set { flag } else { 0 };
    MREPL
        | flag(how.is_after, MAFTER)
        | flag(how.is_before, MBEFORE)
        | flag(how.can_create, MCREATE)
}

/// The first element of the variable `name`.
fn first_element(name: &str) -> Option<String> {
    let mut value = [0; crate::path::PATH_MAX];
    let value = crate::getenv(name, &mut value).ok()?;
    let first = value.split(|&byte| byte == 1).next()?;
    String::from_utf8(first.into()).ok()
}
