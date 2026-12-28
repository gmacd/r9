use super::file::walk_path;
use super::*;
use crate::chan::Chan;
use crate::proc::{Image, MAX_ARGS};
use alloc::vec::Vec;

/// The bytes of one (pointer, length) argument pair in user memory.
const PAIR_LEN: usize = 2 * core::mem::size_of::<u64>();

/// The file an exec loads, read through its device.  The Chan is the exec's own:
/// no open with [`OEXEC`] gives one that is shared.
impl Image for Chan {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        crate::dev::read(self, offset, buf)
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
/// the ones given, as [`Args`](crate::proc::Args) keeps them, free the old
/// address space, let go of the shared memory it had attached, and enter the program with the argument count in x0, the
/// pair array's address in x1, and the stack pointer 16-byte aligned below
/// them; that entry never returns, so every reference the call holds is
/// dropped before it.  A process killed during the call ends there instead
/// of entering the program, and so does one with a note, since the handler goes
/// with the old program.  Any failure before it returns [`ERR`] with the
/// process's error string set and leaves the caller intact, its own address
/// space loaded, and a new address space built before a failure is freed.
pub(super) fn exec(path: u64, len: u64, argv: u64, argc: u64) -> u64 {
    if argc > MAX_ARGS as u64 {
        return failed("too many arguments");
    }
    let argc = argc as usize;
    let chan = match walk_path(path, len).and_then(|chan| crate::dev::open(chan, OEXEC)) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    let loaded = match load_exec(&chan, argv, argc) {
        Ok(loaded) => loaded,
        Err(err) => return failed(err),
    };
    let aspace = loaded.aspace;
    let (entry, sp, entered_argc, entered_argv) =
        (loaded.entry, loaded.sp, loaded.argc, loaded.argv);
    let name = crate::devroot::last_component(chan.name());
    let Some(fdg) = crate::proc::current_fds() else {
        crate::proc::discard_aspace(aspace);
        return failed(crate::dev::ERR_BADFD);
    };
    fdg.close_on_exec();
    drop(fdg);
    let old = crate::proc::replace_image(loaded, name);
    drop(chan);
    crate::arch::aspace_free(old);
    crate::proc::forget_attached();
    crate::arch::aspace_switch(aspace);
    crate::arch::splhi();
    crate::proc::note::before_user(None);
    // SAFETY: `aspace_switch` loaded the new address space, and `entry`,
    // `sp` and the pair array at `argv` are the addresses `load_image`
    // placed in it.
    unsafe { crate::arch::enter_user_args(entry, sp, entered_argc, entered_argv) };
    unreachable!("exec entered the program")
}

/// Copy the caller's argument pairs and their bytes out of user memory, into
/// heap buffers of this call's own, and build the new address space from them
/// and the file.  The slices of the arguments are in the heap too, since
/// [`MAX_ARGS`] of them are large for a stack.  The caller's address space is
/// still loaded for the copies, which the checked copies read through.
fn load_exec(chan: &Chan, argv: u64, argc: usize) -> crate::Result<crate::proc::Loaded> {
    let mut pair_bytes = bounce_buffer(argc * PAIR_LEN)?;
    crate::umem::copy_in(argv as usize, &mut pair_bytes).map_err(|_| crate::dev::ERR_BADADDR)?;
    let mut total = 0usize;
    for i in 0..argc {
        total = total.saturating_add(arg_len(&pair_bytes, i));
    }
    if total > EXEC_ARGS_MAX {
        return Err("too many argument bytes");
    }
    let mut args_buf = bounce_buffer(total)?;
    let mut args: Vec<&[u8]> = Vec::new();
    args.try_reserve_exact(argc).map_err(|_| crate::dev::ERR_NOMEM)?;
    let mut rest = &mut args_buf[..];
    for i in 0..argc {
        let pair = &pair_bytes[i * PAIR_LEN..];
        let ptr = usize::from_le_bytes(pair[..8].try_into().expect("eight bytes"));
        let (arg, after) = rest.split_at_mut(arg_len(&pair_bytes, i));
        crate::umem::copy_in(ptr, arg).map_err(|_| crate::dev::ERR_BADADDR)?;
        args.push(arg);
        rest = after;
    }
    crate::proc::load_image(chan, &args)
}

/// The length of argument `i` in the copied pair bytes: the second u64 of
/// its pair, little-endian.
fn arg_len(pair_bytes: &[u8], i: usize) -> usize {
    let pair = &pair_bytes[i * PAIR_LEN..];
    usize::from_le_bytes(pair[8..PAIR_LEN].try_into().expect("eight bytes"))
}
