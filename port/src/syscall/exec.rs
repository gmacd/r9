use super::file::walk_path;
use super::*;
use crate::chan::Chan;
use crate::proc::MAX_ARGS;
use crate::qlock::QLock;
use alloc::sync::Arc;

/// The bytes of one (pointer, length) argument pair in user memory.
const PAIR_LEN: usize = 2 * core::mem::size_of::<u64>();

/// The buffer the `exec` call reads an image into and copies the argument
/// pairs and the argument bytes into.
struct ExecBuf {
    image: [u8; EXEC_IMAGE_MAX],
    pairs: [u8; MAX_ARGS * PAIR_LEN],
    args: [u8; EXEC_ARGS_MAX],
}

/// The [`ExecBuf`] the `exec` call works in, behind a sleeping lock: the
/// image read may sleep, and a process preempted in the call must not
/// share the buffer with another exec.
static EXEC_BUF: QLock<ExecBuf> = QLock::new(ExecBuf {
    image: [0; EXEC_IMAGE_MAX],
    pairs: [0; MAX_ARGS * PAIR_LEN],
    args: [0; EXEC_ARGS_MAX],
});

/// Replace the running process with the program the path at `path`, a
/// pointer, and `len` its byte length names: `argv` points to `argc`
/// pairs of (pointer, length) in the caller's memory, at most
/// [`MAX_ARGS`] arguments carrying at most
/// [`EXEC_ARGS_MAX`] bytes between them.  The call opens the file with
/// [`OEXEC`], reads it through its Chan into the exec buffer — an image
/// with bytes past the buffer fails — parses it and builds the new address
/// space, with the arguments placed at the top of the new stack as an
/// array of (pointer, length) pairs followed by the bytes.  Only when all
/// of that has succeeded does it close the descriptors opened with
/// [`OCEXEC`], replace the process's address space and segments, set the
/// process's name to the last path element and its recorded arguments to
/// the ones given, as [`Args`](crate::proc::Args) keeps them, free the old
/// address space, and enter the program with the argument count in x0, the
/// pair array's address in x1, and the stack pointer 16-byte aligned below
/// them; that entry never returns, so every reference the call holds is
/// dropped before it.  A process killed during the call ends there instead
/// of entering the program.  Any failure before it returns [`ERR`] with the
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
    let loaded = match EXEC_BUF.with(|buf| load_exec(buf, &chan, argv, argc)) {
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
    crate::arch::aspace_switch(aspace);
    crate::arch::splhi();
    crate::proc::end_if_killed();
    // SAFETY: `aspace_switch` loaded the new address space, and `entry`,
    // `sp` and the pair array at `argv` are the addresses `load_image`
    // placed in it.
    unsafe { crate::arch::enter_user_args(entry, sp, entered_argc, entered_argv) };
    unreachable!("exec entered the program")
}

/// Under the exec lock: copy the caller's argument pairs and their bytes
/// out of user memory, read the image through the Chan into the buffer,
/// and build the new address space from them.  The caller's address space
/// is still loaded, which is what the checked copies read through, and the
/// buffer is the lock's, so no other exec shares it.
fn load_exec(
    buf: &mut ExecBuf,
    chan: &Arc<Chan>,
    argv: u64,
    argc: usize,
) -> crate::Result<crate::proc::Loaded> {
    let pair_bytes = &mut buf.pairs[..argc * PAIR_LEN];
    crate::umem::copy_in(argv as usize, pair_bytes).map_err(|_| crate::dev::ERR_BADADDR)?;
    let pair_bytes = &buf.pairs[..];
    let mut total = 0usize;
    for i in 0..argc {
        total = total.saturating_add(arg_len(pair_bytes, i));
    }
    if total > EXEC_ARGS_MAX {
        return Err("too many argument bytes");
    }
    let args_buf: &mut [u8] = &mut buf.args;
    let mut at = 0usize;
    for i in 0..argc {
        let pair = &pair_bytes[i * PAIR_LEN..];
        let ptr = usize::from_le_bytes(pair[..8].try_into().expect("eight bytes"));
        let len = arg_len(pair_bytes, i);
        crate::umem::copy_in(ptr, &mut args_buf[at..at + len])
            .map_err(|_| crate::dev::ERR_BADADDR)?;
        at += len;
    }
    let mut args: [&[u8]; MAX_ARGS] = [&[]; MAX_ARGS];
    let mut at = 0usize;
    for (i, arg) in args.iter_mut().enumerate().take(argc) {
        let len = arg_len(pair_bytes, i);
        *arg = &args_buf[at..at + len];
        at += len;
    }
    let n = crate::dev::read(chan, 0, &mut buf.image)?;
    if n == EXEC_IMAGE_MAX {
        let mut probe = [0u8; 1];
        if crate::dev::read(chan, EXEC_IMAGE_MAX as u64, &mut probe)? > 0 {
            return Err("image too large");
        }
    }
    crate::proc::load_image(&buf.image[..n], &args[..argc])
}

/// The length of argument `i` in the copied pair bytes: the second u64 of
/// its pair, little-endian.
fn arg_len(pair_bytes: &[u8], i: usize) -> usize {
    let pair = &pair_bytes[i * PAIR_LEN..];
    usize::from_le_bytes(pair[8..PAIR_LEN].try_into().expect("eight bytes"))
}
