use super::file::{copy_path, on_raw_path};
use super::*;
use crate::chan::Chan;
use crate::dev::PATH_MAX;
use crate::proc::text::Edition;
use crate::proc::{ERR_CHANGED, Image, MAX_ARGS};
use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;

/// The bytes of one (pointer, length) argument pair in user memory.
const PAIR_LEN: usize = 2 * core::mem::size_of::<u64>();

/// The most bytes of the first line of a script, with its newline.
const LINE_MAX: usize = 256;

/// What a script starts with.
const SCRIPT_MARK: &[u8] = b"#!";

/// The error string for a script whose first line names no interpreter, or one that
/// is a script too.
const ERR_BADHEADER: &str = "exec header invalid";

/// The error string for more than [`MAX_ARGS`] arguments.
const ERR_MANYARGS: &str = "too many arguments";

/// The name of a script's interpreter, and the argument for it when there is one.
type Interpreter<'a> = (&'a [u8], Option<&'a [u8]>);

/// What an exec has when nothing can fail any more.
struct Ready {
    loaded: crate::proc::Loaded,
    /// The file that the exec named, whose name the process gets.
    chan: Arc<Chan>,
    /// The file of the program, which for a script is another one, and what it held before it
    /// was read.
    program: Arc<Chan>,
    edition: Option<Edition>,
}

/// The file an exec loads, read through its device, and its first bytes, which
/// tell a script from a program.  The Chan is the exec's own: no open with
/// [`OEXEC`] gives one that is shared.
struct Program {
    chan: Arc<Chan>,
    start: [u8; LINE_MAX],
    len: usize,
    /// What the file held when it had been opened and nothing of it read.
    edition: Option<Edition>,
}

impl Image for Program {
    /// What is wholly in the first bytes comes from there, so a small program's
    /// headers are not read twice.
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        let rest = usize::try_from(offset).ok().and_then(|at| self.start().get(at..));
        match rest.and_then(|rest| rest.get(..buf.len())) {
            Some(bytes) => {
                buf.copy_from_slice(bytes);
                Ok(buf.len())
            }
            None => crate::dev::read(&self.chan, offset, buf),
        }
    }

    fn edition(&self) -> Option<Edition> {
        Edition::of(&self.chan)
    }
}

impl Program {
    /// Open the file `path`, as it was given to the exec or in a script, and read its
    /// first bytes: one read's worth, or for a script its first line.  This stops
    /// between two reads for whatever would interrupt a sleep, as the load does.  It is
    /// in the heap, since an exec may need two and a kernel stack is small.
    #[inline(never)]
    fn open(path: &[u8]) -> crate::Result<Box<Program>> {
        let chan = on_raw_path(path, |ns, path| crate::namespace::lookup(ns, path, true))?;
        let chan = crate::dev::open(chan, OEXEC)?;
        let edition = Edition::of(&chan);
        let program = Program { chan, start: [0; LINE_MAX], len: 0, edition };
        let mut program = Box::try_new(program).map_err(|_| crate::dev::ERR_NOMEM)?;
        while program.len < LINE_MAX {
            let room = &mut program.start[program.len..];
            let n = crate::dev::read(&program.chan, program.len as u64, room)?.min(room.len());
            crate::proc::check_interrupted()?;
            program.len += n;
            let start = program.start();
            let may_be_script = start.iter().zip(SCRIPT_MARK).all(|(byte, mark)| byte == mark);
            if n == 0 || !may_be_script || start.contains(&b'\n') {
                break;
            }
        }
        Ok(program)
    }

    /// The first bytes of the file.
    fn start(&self) -> &[u8] {
        &self.start[..self.len]
    }

    /// What the first line of a script names, or `None` for a file that is no script.
    /// Blanks may come before, between and after the two words.  A third is refused.
    fn interpreter(&self) -> crate::Result<Option<Interpreter<'_>>> {
        let Some(rest) = self.start().strip_prefix(SCRIPT_MARK) else {
            return Ok(None);
        };
        let end = rest.iter().position(|&byte| byte == b'\n').ok_or(ERR_BADHEADER)?;
        let is_blank = |byte: &u8| matches!(byte, b' ' | b'\t');
        let mut words = rest[..end].split(is_blank).filter(|word| !word.is_empty());
        match (words.next(), words.next(), words.next()) {
            (Some(name), arg, None) => Ok(Some((name, arg))),
            _ => Err(ERR_BADHEADER),
        }
    }
}

/// Replace the running process with the program the path at `path`, a
/// pointer, and `len` its byte length names: `argv` points to `argc`
/// pairs of (pointer, length) in the caller's memory, at most
/// [`MAX_ARGS`] arguments carrying at most
/// [`EXEC_ARGS_MAX`] bytes between them.  The call opens the file with
/// [`OEXEC`] and builds the new address space from it with
/// [`load_image`](crate::proc::load_image), a piece at a time and with no lock
/// held, with the arguments placed at the top of the new stack as an
/// array of (pointer, length) pairs followed by the bytes.  Only when all
/// of that has succeeded does it close the descriptors opened with
/// [`OCEXEC`], replace the process's address space and segments, set the
/// process's name to the last path element and its recorded arguments to
/// the ones given, as [`Args`](crate::proc::Args) keeps them, detach its shared
/// memory, free the old address space, and enter the program with the argument
/// count in x0, the pair array's address in x1, and the stack pointer 16-byte
/// aligned below them; that entry never returns, so every reference the call holds is
/// dropped before it.  A process killed during the call ends there instead
/// of entering the program, and so does one with a note, since the handler goes
/// with the old program.  Any failure before it returns [`ERR`] with the
/// process's error string set and leaves the caller intact, its own address
/// space loaded, and a new address space built before a failure is freed.
///
/// A file that starts with `#!` is a script, which the program its first line names
/// runs, found by its path in the caller's name space and checked as any other.  That
/// program's arguments are its name and the argument in the line, both as they are
/// there, `path` as it was given, and then the caller's without the first, and the
/// limits are for these.  The process takes the script's name.
///
/// The text comes from a process that runs the same file, when there is one, as
/// [`text`](crate::proc::text) says.  When the file changes meanwhile the call starts again
/// and reads all of it.
pub(super) fn exec(path: u64, len: u64, argv: u64, argc: u64) -> u64 {
    if argc > MAX_ARGS as u64 {
        return failed(ERR_MANYARGS);
    }
    let load = |shares| load_path(path, len, argv, argc as usize, shares);
    let loaded = match load(true) {
        Err(ERR_CHANGED) => load(false),
        loaded => loaded,
    };
    let Ready { loaded, chan, program, edition } = match loaded {
        Ok(loaded) => loaded,
        Err(err) => return failed(err),
    };
    let aspace = loaded.aspace;
    let (entry, sp, entered_argc, entered_argv) =
        (loaded.entry, loaded.sp, loaded.argc, loaded.argv);
    let name = crate::devroot::last_component(chan.name());
    let Some(fdg) = crate::proc::current_fds() else {
        loaded.discard();
        return failed(crate::dev::ERR_BADFD);
    };
    fdg.close_on_exec();
    drop(fdg);
    let old = crate::proc::replace_image(loaded, name, program.name(), edition);
    drop((chan, program));
    crate::proc::free_replaced(old);
    crate::arch::aspace_switch(aspace);
    crate::arch::splhi();
    crate::proc::note::before_user(None);
    // SAFETY: `aspace_switch` loaded the new address space, and `entry`,
    // `sp` and the pair array at `argv` are the addresses `load_image`
    // placed in it.
    unsafe { crate::arch::enter_user_args(entry, sp, entered_argc, entered_argv) };
    unreachable!("exec entered the program")
}

/// Load the file the path at `path`, a pointer, and `len` its byte length names, or
/// its interpreter.
/// Its text is shared with others only when `shares` says so: a load that took one and fails with
/// [`ERR_CHANGED`] is made again without.
#[inline(never)]
fn load_path(path: u64, len: u64, argv: u64, argc: usize, shares: bool) -> crate::Result<Ready> {
    let mut raw = [0u8; PATH_MAX];
    let path = copy_path(path, len, &mut raw)?;
    let file = Program::open(path)?;
    let (loaded, program, edition) = match file.interpreter()? {
        None => {
            let none = core::iter::empty();
            (load_exec(&file, none, argv, argc, shares)?, Arc::clone(&file.chan), file.edition)
        }
        Some((name, arg)) => {
            let interpreter = Program::open(name)?;
            if interpreter.start().starts_with(SCRIPT_MARK) {
                return Err(ERR_BADHEADER);
            }
            let first = [Some(name), arg, Some(path)].into_iter().flatten();
            let loaded = load_exec(&interpreter, first, argv, argc, shares)?;
            (loaded, Arc::clone(&interpreter.chan), interpreter.edition)
        }
    };
    Ok(Ready { loaded, chan: Arc::clone(&file.chan), program, edition })
}

/// Build a new address space from `file` and the arguments: `first`, in place of the
/// caller's first when there are any, and then the caller's, whose pairs and bytes are
/// copied out of user memory into heap buffers of this call's own.  The slices of the
/// arguments are in the heap too, since [`MAX_ARGS`] of them are large for a stack.
/// The caller's address space is still loaded for the copies, which the checked
/// copies read through.
fn load_exec<'a>(
    file: &Program,
    first: impl Iterator<Item = &'a [u8]> + Clone,
    argv: u64,
    argc: usize,
    shares: bool,
) -> crate::Result<crate::proc::Loaded> {
    let before = first.clone().count();
    let given = before.min(1).min(argc)..argc;
    if before + given.len() > MAX_ARGS {
        return Err(ERR_MANYARGS);
    }
    let mut pair_bytes = bounce_buffer(argc * PAIR_LEN)?;
    crate::umem::copy_in(argv as usize, &mut pair_bytes).map_err(|_| crate::dev::ERR_BADADDR)?;
    let mut total = 0usize;
    for i in given.clone() {
        total = total.saturating_add(arg_len(&pair_bytes, i));
    }
    if total.saturating_add(first.clone().map(<[u8]>::len).sum()) > EXEC_ARGS_MAX {
        return Err("too many argument bytes");
    }
    let mut args_buf = bounce_buffer(total)?;
    let mut args: Vec<&[u8]> = Vec::new();
    args.try_reserve_exact(before + given.len()).map_err(|_| crate::dev::ERR_NOMEM)?;
    args.extend(first);
    let mut rest = &mut args_buf[..];
    for i in given {
        let pair = &pair_bytes[i * PAIR_LEN..];
        let ptr = usize::from_le_bytes(pair[..8].try_into().expect("eight bytes"));
        let (arg, after) = rest.split_at_mut(arg_len(&pair_bytes, i));
        crate::umem::copy_in(ptr, arg).map_err(|_| crate::dev::ERR_BADADDR)?;
        args.push(arg);
        rest = after;
    }
    let loaded = crate::proc::load_image(file, file.edition.filter(|_| shares), &args)?;
    Ok(crate::proc::Loaded { file: Some(Arc::clone(&file.chan)), ..loaded })
}

/// The length of argument `i` in the copied pair bytes: the second u64 of
/// its pair, little-endian.
fn arg_len(pair_bytes: &[u8], i: usize) -> usize {
    let pair = &pair_bytes[i * PAIR_LEN..];
    usize::from_le_bytes(pair[8..PAIR_LEN].try_into().expect("eight bytes"))
}
