//! `FILE`s: files that are read or written through a buffer, never both.

use alloc::{boxed::Box, format, vec::Vec};
use core::cell::RefCell;
use core::ffi::{VaList, c_char, c_int, c_long};
use core::mem::ManuallyDrop;
use core::ptr;
use core::sync::atomic::{AtomicI32, Ordering};

use libr9::{Error, File, OREAD, OWRITE, Output, SEEK_CUR, SEEK_END, SEEK_SET, Stat};

use crate::{format_to, text};

/// The bytes read or written at once.
const BUFFER: usize = 8192;

const EOF: c_int = -1;

/// What `errno` is after a failure, as `errno.h` has them.
const ENOENT: c_int = 2;
const EIO: c_int = 5;
const EEXIST: c_int = 17;
const EISDIR: c_int = 21;
const EINVAL: c_int = 22;

/// C's `errno`.
#[unsafe(no_mangle)]
static errno: AtomicI32 = AtomicI32::new(0);

fn fail(why: c_int) {
    errno.store(why, Ordering::Relaxed);
}

fn note(err: &Error) {
    fail(if err.is_not_found() { ENOENT } else { EIO });
}

/// C's `FILE`.
pub struct Stream {
    kind: Kind,
    is_at_end: bool,
    has_failed: bool,
}

enum Kind {
    Out,
    Err,
    /// `buffer` was read from before the place where the file is, and `at` bytes of it are used.
    Reader {
        file: File,
        buffer: Vec<u8>,
        at: usize,
    },
    /// `buffer` is still to be written.
    Writer {
        file: File,
        buffer: Vec<u8>,
    },
}

impl Stream {
    const fn new(kind: Kind) -> Stream {
        Stream { kind, is_at_end: false, has_failed: false }
    }

    /// Note a failure, and return whether there was none.
    fn check(&mut self, done: Result<(), Error>) -> bool {
        if let Err(err) = &done {
            note(err);
            self.has_failed = true;
        }
        done.is_ok()
    }

    fn write(&mut self, bytes: &[u8]) -> bool {
        let done = match &mut self.kind {
            Kind::Out => {
                print(bytes);
                Ok(())
            }
            Kind::Err => File::from_fd(2).write(bytes),
            Kind::Reader { .. } => Err("not open for writing".into()),
            Kind::Writer { file, buffer } => {
                let mut done = Ok(());
                if buffer.len() + bytes.len() > BUFFER {
                    done = send(file, buffer);
                }
                if done.is_ok() {
                    if bytes.len() >= BUFFER {
                        done = file.write(bytes);
                    } else {
                        buffer.extend_from_slice(bytes);
                    }
                }
                done
            }
        };
        self.check(done)
    }

    fn flush(&mut self) -> bool {
        let done = match &mut self.kind {
            Kind::Out => {
                Output::stdout().flush();
                Ok(())
            }
            Kind::Writer { file, buffer } => send(file, buffer),
            Kind::Err | Kind::Reader { .. } => Ok(()),
        };
        self.check(done)
    }

    /// Read until `to` is full or the file ends, and return how much there was.
    fn read(&mut self, to: &mut [u8]) -> usize {
        let mut got = 0;
        while got < to.len() {
            let Kind::Reader { file, buffer, at } = &mut self.kind else {
                self.check(Err("not open for reading".into()));
                return got;
            };
            if *at < buffer.len() {
                let len = (buffer.len() - *at).min(to.len() - got);
                to[got..got + len].copy_from_slice(&buffer[*at..*at + len]);
                *at += len;
                got += len;
                continue;
            }
            // A large read goes straight where it is wanted.
            let read = if to.len() - got >= BUFFER {
                buffer.clear();
                *at = 0;
                file.read(&mut to[got..]).inspect(|len| got += len)
            } else {
                buffer.resize(BUFFER, 0);
                let read = file.read(buffer);
                buffer.truncate(*read.as_ref().unwrap_or(&0));
                *at = 0;
                read
            };
            match read {
                Ok(0) => {
                    self.is_at_end = true;
                    return got;
                }
                Ok(_) => {}
                Err(err) => {
                    self.check(Err(err));
                    return got;
                }
            }
        }
        got
    }

    /// The place in the file where the next byte is read or written.
    fn place(&self) -> Result<u64, Error> {
        match &self.kind {
            Kind::Out | Kind::Err => Err("no place in the output".into()),
            Kind::Reader { file, buffer, at } => {
                Ok(file.seek(0, SEEK_CUR)? - (buffer.len() - at) as u64)
            }
            Kind::Writer { file, buffer } => Ok(file.seek(0, SEEK_CUR)? + buffer.len() as u64),
        }
    }

    fn seek(&mut self, offset: i64, whence: c_int) -> Result<(), Error> {
        let to = match whence {
            0 => offset,
            1 => (self.place()? as i64).checked_add(offset).ok_or("too far")?,
            2 => offset,
            _ => return Err("bad whence".into()),
        };
        let whence = if whence == 2 { SEEK_END } else { SEEK_SET };
        if whence == SEEK_SET && to < 0 {
            return Err("before the start".into());
        }
        match &mut self.kind {
            Kind::Out | Kind::Err => return Err("no place in the output".into()),
            Kind::Reader { file, buffer, at } => {
                let end = file.seek(0, SEEK_CUR)?;
                let start = end - buffer.len() as u64;
                if whence == SEEK_SET && (start..=end).contains(&(to as u64)) {
                    *at = (to as u64 - start) as usize;
                } else {
                    file.seek(to, whence)?;
                    buffer.clear();
                    *at = 0;
                }
            }
            Kind::Writer { file, buffer } => {
                send(file, buffer)?;
                file.seek(to, whence)?;
            }
        }
        self.is_at_end = false;
        Ok(())
    }
}

/// Write what is in `buffer`, which is empty afterwards, even if that fails.
fn send(file: &File, buffer: &mut Vec<u8>) -> Result<(), Error> {
    let done = if buffer.is_empty() { Ok(()) } else { file.write(buffer) };
    buffer.clear();
    done
}

/// Print `bytes`.  They go out before the program reads, sleeps or ends, or when there are many.
pub fn print(bytes: &[u8]) {
    ManuallyDrop::new(Output::stdout()).write(bytes);
}

/// A `FILE` that is always there.
#[repr(transparent)]
struct Standard(*mut Stream);

// SAFETY: a process has one thread.
unsafe impl Sync for Standard {}

static mut OUT: Stream = Stream::new(Kind::Out);
static mut ERR: Stream = Stream::new(Kind::Err);

#[unsafe(no_mangle)]
static stdout: Standard = Standard(&raw mut OUT);
#[unsafe(no_mangle)]
static stderr: Standard = Standard(&raw mut ERR);

/// The open files that are written to.
struct Writers(RefCell<Vec<*mut Stream>>);

// SAFETY: a process has one thread.
unsafe impl Sync for Writers {}

static WRITERS: Writers = Writers(RefCell::new(Vec::new()));

/// Write what is still in the buffers of all files, and return whether that went well.
pub fn flush_all() -> bool {
    // SAFETY: the output is always there, and `fclose` takes a file off the list.  No call of
    // this library has one of them now, as it calls no C that could come back here.
    let flush = |file: *mut Stream| unsafe { &mut *file }.flush();
    let mut is_done = flush(stdout.0);
    for file in WRITERS.0.borrow().iter() {
        is_done &= flush(*file);
    }
    is_done
}

/// The path that C gives, if it is text.
///
/// # Safety
///
/// `path` is a C string.
unsafe fn path(path: *const c_char) -> Option<&'static str> {
    // SAFETY: the caller's.
    let path = core::str::from_utf8(unsafe { text::bytes(path) }).ok();
    if path.is_none() {
        fail(EINVAL);
    }
    path
}

/// 0 when it was done, and otherwise -1, with the error in `errno`.
fn result(done: Result<(), Error>) -> c_int {
    match done {
        Ok(()) => 0,
        Err(err) => {
            note(&err);
            -1
        }
    }
}

/// Open a file to read it, by the mode `r`, or to write it from its start, by `w`.
///
/// # Safety
///
/// Both are C strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fopen(name: *const c_char, mode: *const c_char) -> *mut Stream {
    // SAFETY: the caller's.
    let (Some(path), mode) = (unsafe { path(name) }, unsafe { text::bytes(mode) }) else {
        return ptr::null_mut();
    };
    let kind = match mode {
        b"r" | b"rb" => File::open(path, OREAD).and_then(|file| {
            let is_dir = file.stat()?.mode & libr9::DMDIR != 0;
            Ok((is_dir, Kind::Reader { file, buffer: Vec::new(), at: 0 }))
        }),
        b"w" | b"wb" => File::create(path, OWRITE, 0o666)
            .map(|file| (false, Kind::Writer { file, buffer: Vec::new() })),
        _ => {
            fail(EINVAL);
            return ptr::null_mut();
        }
    };
    match kind {
        Ok((false, kind)) => {
            let is_writer = matches!(kind, Kind::Writer { .. });
            let file = Box::into_raw(Box::new(Stream::new(kind)));
            if is_writer {
                WRITERS.0.borrow_mut().push(file);
            }
            file
        }
        Ok((true, _)) => {
            fail(EISDIR);
            ptr::null_mut()
        }
        Err(err) => {
            note(&err);
            ptr::null_mut()
        }
    }
}

/// # Safety
///
/// `file` is an open `FILE`, which no one uses afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fclose(file: *mut Stream) -> c_int {
    // SAFETY: the caller's.
    let mut is_done = unsafe { &mut *file }.flush();
    if file != stdout.0 && file != stderr.0 {
        WRITERS.0.borrow_mut().retain(|writer| *writer != file);
        // SAFETY: `fopen` made it so.
        let stream = *unsafe { Box::from_raw(file) };
        if let Kind::Reader { file, .. } | Kind::Writer { file, .. } = stream.kind {
            is_done &= result(file.close()) == 0;
        }
    }
    if is_done { 0 } else { EOF }
}

/// # Safety
///
/// `file` is an open `FILE`, or null for all of them.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fflush(file: *mut Stream) -> c_int {
    let is_done = match file.is_null() {
        true => flush_all(),
        // SAFETY: the caller's.
        false => unsafe { &mut *file }.flush(),
    };
    if is_done { 0 } else { EOF }
}

/// # Safety
///
/// `to` has `count` times `size` bytes, and `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fread(to: *mut u8, size: usize, count: usize, file: *mut Stream) -> usize {
    let Some(len @ 1..) = size.checked_mul(count) else { return 0 };
    // SAFETY: the caller's.
    let (file, to) = unsafe { (&mut *file, core::slice::from_raw_parts_mut(to, len)) };
    file.read(to) / size
}

/// # Safety
///
/// `from` has `count` times `size` bytes, and `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fwrite(
    from: *const u8,
    size: usize,
    count: usize,
    file: *mut Stream,
) -> usize {
    let Some(len @ 1..) = size.checked_mul(count) else { return 0 };
    // SAFETY: the caller's.
    let (file, from) = unsafe { (&mut *file, core::slice::from_raw_parts(from, len)) };
    if file.write(from) { count } else { 0 }
}

/// # Safety
///
/// `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fseek(file: *mut Stream, offset: c_long, whence: c_int) -> c_int {
    // SAFETY: the caller's.
    result(unsafe { &mut *file }.seek(offset, whence))
}

/// # Safety
///
/// `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ftell(file: *mut Stream) -> c_long {
    // SAFETY: the caller's.
    match unsafe { &*file }.place() {
        Ok(place) => place as c_long,
        Err(err) => {
            note(&err);
            -1
        }
    }
}

/// # Safety
///
/// `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn feof(file: *mut Stream) -> c_int {
    // SAFETY: the caller's.
    unsafe { &*file }.is_at_end.into()
}

/// # Safety
///
/// `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ferror(file: *mut Stream) -> c_int {
    // SAFETY: the caller's.
    unsafe { &*file }.has_failed.into()
}

/// # Safety
///
/// `file` is an open `FILE`, `format` is a C string, and `args` has what it says.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vfprintf(
    file: *mut Stream,
    format: *const c_char,
    mut args: VaList,
) -> c_int {
    // SAFETY: the caller's.
    let file = unsafe { &mut *file };
    let mut is_done = true;
    let mut write = |bytes: &[u8]| is_done &= file.write(bytes);
    // SAFETY: the caller's.
    let len = unsafe { format_to(&mut write, format, &mut args) };
    if is_done { len } else { -1 }
}

/// # Safety
///
/// As for [`vfprintf`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fprintf(file: *mut Stream, format: *const c_char, args: ...) -> c_int {
    // SAFETY: the caller's.
    unsafe { vfprintf(file, format, args) }
}

/// # Safety
///
/// `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fgetc(file: *mut Stream) -> c_int {
    let mut byte = [0];
    // SAFETY: the caller's.
    if unsafe { &mut *file }.read(&mut byte) == 1 { byte[0].into() } else { EOF }
}

/// # Safety
///
/// `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fputc(byte: c_int, file: *mut Stream) -> c_int {
    // SAFETY: the caller's.
    if unsafe { &mut *file }.write(&[byte as u8]) { c_int::from(byte as u8) } else { EOF }
}

/// # Safety
///
/// `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn putc(byte: c_int, file: *mut Stream) -> c_int {
    // SAFETY: the caller's.
    unsafe { fputc(byte, file) }
}

/// # Safety
///
/// `string` is a C string, and `file` is an open `FILE`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fputs(string: *const c_char, file: *mut Stream) -> c_int {
    // SAFETY: the caller's.
    if unsafe { (*file).write(text::bytes(string)) } { 0 } else { EOF }
}

/// # Safety
///
/// `name` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn remove(name: *const c_char) -> c_int {
    // SAFETY: the caller's.
    let Some(path) = (unsafe { path(name) }) else { return -1 };
    result(libr9::path_remove(path))
}

/// Behind the name of a file while [`rename`] puts another in its place.
const ASIDE: &str = ".~old";

/// Finish what a [`rename`] to `path` left when it was cut short: the old file gets its name back,
/// or goes if the new one is in place.
pub fn finish_rename(path: &str) -> Result<(), Error> {
    let aside = format!("{path}{ASIDE}");
    match libr9::path_stat(&aside) {
        Err(err) if err.is_not_found() => return Ok(()),
        Err(err) => return Err(err),
        Ok(_) => {}
    }
    match libr9::path_stat(path) {
        Err(err) if err.is_not_found() => set_name(&aside, file_name(path)),
        Err(err) => Err(err),
        Ok(_) => libr9::path_remove(&aside),
    }
}

fn set_name(path: &str, name: &str) -> Result<(), Error> {
    libr9::path_wstat(path, &Stat { name, ..Stat::unchanged() })
}

fn file_name(path: &str) -> &str {
    path.rsplit_once('/').map_or(path, |(_, name)| name)
}

/// Give a file another name in its directory, and take away the file that has it.  That one has
/// another name in between, and gets its own back if this fails.
///
/// # Safety
///
/// Both are C strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rename(old: *const c_char, new: *const c_char) -> c_int {
    // SAFETY: the caller's.
    let (Some(old), Some(new)) = (unsafe { path(old) }, unsafe { path(new) }) else { return -1 };
    let split = |path: &'static str| path.rsplit_once('/').unwrap_or((".", path));
    let ((old_dir, old_name), (new_dir, name)) = (split(old), split(new));
    if old_dir != new_dir {
        fail(EINVAL);
        return -1;
    }
    let is_dir = match libr9::path_stat(old) {
        Ok(stat) => stat.mode & libr9::DMDIR != 0,
        Err(err) => return result(Err(err)),
    };
    if old_name == name {
        return 0;
    }
    if let Err(err) = finish_rename(new) {
        return result(Err(err));
    }
    match libr9::path_stat(new) {
        Err(err) if err.is_not_found() => return result(set_name(old, name)),
        Err(err) => return result(Err(err)),
        Ok(stat) if is_dir || stat.mode & libr9::DMDIR != 0 => {
            fail(if is_dir { EEXIST } else { EISDIR });
            return -1;
        }
        Ok(_) => {}
    }
    let aside = format!("{name}{ASIDE}");
    let aside_path = format!("{new}{ASIDE}");
    result(set_name(new, &aside).and_then(|()| match set_name(old, name) {
        Ok(()) => {
            // The new file is in place: what is left here goes at the next call.
            let _ = libr9::path_remove(&aside_path);
            Ok(())
        }
        Err(err) => {
            let _ = set_name(&aside_path, name);
            Err(err)
        }
    }))
}

/// # Safety
///
/// `name` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mkdir(name: *const c_char, mode: u32) -> c_int {
    // SAFETY: the caller's.
    let Some(path) = (unsafe { path(name) }) else { return -1 };
    if libr9::path_stat(path).is_ok() {
        fail(EEXIST);
        return -1;
    }
    result(File::create(path, OREAD, libr9::DMDIR | (mode & 0o777)).map(drop))
}
