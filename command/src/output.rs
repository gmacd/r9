//! What a program has written that is not yet in its files.

use alloc::vec::Vec;

use crate::{BLOCK_LEN, Error};

/// The buffers of a program's output, one for each descriptor written to.  They
/// are in one place so that whatever ends the program can write them all out.
///
/// Each call is given the way to write bytes to a descriptor.  Bytes it fails to
/// write are dropped, and the error returned, so an error comes once.
pub struct OutputBuffers {
    buffers: Vec<Buffer>,
}

struct Buffer {
    fd: u64,
    bytes: Vec<u8>,
}

impl OutputBuffers {
    /// No buffers.
    pub const fn new() -> OutputBuffers {
        OutputBuffers { buffers: Vec::new() }
    }

    /// Add `bytes` to what goes to `fd`.  A buffer that is full is written when
    /// more follows, so up to [`BLOCK_LEN`] bytes go out in one write.  Without
    /// memory for a buffer the bytes go straight out.
    pub fn write(
        &mut self,
        fd: u64,
        mut bytes: &[u8],
        mut out: impl FnMut(u64, &[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let Some(buffer) = self.buffer(fd) else { return out(fd, bytes) };
        while !bytes.is_empty() {
            if buffer.bytes.len() == BLOCK_LEN {
                buffer.flush(&mut out)?;
            }
            if buffer.bytes.is_empty() && bytes.len() >= BLOCK_LEN {
                return out(fd, bytes);
            }
            let room = BLOCK_LEN - buffer.bytes.len();
            let (now, later) = bytes.split_at(bytes.len().min(room));
            buffer.bytes.extend_from_slice(now);
            bytes = later;
        }
        Ok(())
    }

    /// Write every buffer out, and return the first error once all were tried.
    pub fn flush(
        &mut self,
        mut out: impl FnMut(u64, &[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let mut result = Ok(());
        for buffer in &mut self.buffers {
            result = result.and(buffer.flush(&mut out));
        }
        result
    }

    /// Drop the buffer of `fd`, and what is in it.
    pub fn forget(&mut self, fd: u64) {
        self.buffers.retain(|buffer| buffer.fd != fd);
    }

    /// The buffer of `fd`, made if there is none, or `None` without the memory.
    fn buffer(&mut self, fd: u64) -> Option<&mut Buffer> {
        let at = match self.buffers.iter().position(|buffer| buffer.fd == fd) {
            Some(at) => at,
            None => {
                let mut bytes = Vec::new();
                bytes.try_reserve_exact(BLOCK_LEN).ok()?;
                self.buffers.try_reserve(1).ok()?;
                self.buffers.push(Buffer { fd, bytes });
                self.buffers.len() - 1
            }
        };
        self.buffers.get_mut(at)
    }
}

impl Default for OutputBuffers {
    fn default() -> OutputBuffers {
        OutputBuffers::new()
    }
}

impl Buffer {
    fn flush(
        &mut self,
        out: &mut impl FnMut(u64, &[u8]) -> Result<(), Error>,
    ) -> Result<(), Error> {
        if self.bytes.is_empty() {
            return Ok(());
        }
        let result = out(self.fd, &self.bytes);
        self.bytes.clear();
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testalloc::with_allocations;
    use alloc::vec;

    type Writes = Vec<(u64, Vec<u8>)>;

    fn keep(writes: &mut Writes) -> impl FnMut(u64, &[u8]) -> Result<(), Error> {
        |fd, bytes| {
            writes.push((fd, bytes.to_vec()));
            Ok(())
        }
    }

    #[test]
    fn small_writes_go_out_as_one() {
        let (mut outputs, mut writes) = (OutputBuffers::new(), Writes::new());
        for part in [&b"a"[..], b"", b" b", b"\n"] {
            assert_eq!(outputs.write(1, part, keep(&mut writes)), Ok(()));
        }
        assert!(writes.is_empty());
        assert_eq!(outputs.flush(keep(&mut writes)), Ok(()));
        assert_eq!(outputs.flush(keep(&mut writes)), Ok(()));
        assert_eq!(writes, [(1, b"a b\n".to_vec())]);
    }

    #[test]
    fn a_full_buffer_goes_out_when_more_follows() {
        let (mut outputs, mut writes) = (OutputBuffers::new(), Writes::new());
        let nearly = vec![b'x'; BLOCK_LEN - 1];
        assert_eq!(outputs.write(1, &nearly, keep(&mut writes)), Ok(()));
        assert_eq!(outputs.write(1, b"y", keep(&mut writes)), Ok(()));
        assert!(writes.is_empty());
        assert_eq!(outputs.write(1, b"z", keep(&mut writes)), Ok(()));
        assert_eq!(writes, [(1, [&nearly[..], b"y"].concat())]);
    }

    #[test]
    fn a_long_write_keeps_its_place() {
        let (mut outputs, mut writes) = (OutputBuffers::new(), Writes::new());
        let long: Vec<u8> = (0..3 * BLOCK_LEN + 5).map(|i| i as u8).collect();
        assert_eq!(outputs.write(1, b"first", keep(&mut writes)), Ok(()));
        assert_eq!(outputs.write(1, &long, keep(&mut writes)), Ok(()));
        assert_eq!(outputs.write(1, b"last", keep(&mut writes)), Ok(()));
        assert_eq!(outputs.flush(keep(&mut writes)), Ok(()));
        let all: Vec<u8> = writes.into_iter().flat_map(|(_, bytes)| bytes).collect();
        assert_eq!(all, [b"first", &long[..], b"last"].concat());
    }

    #[test]
    fn each_descriptor_has_its_own_buffer() {
        let (mut outputs, mut writes) = (OutputBuffers::new(), Writes::new());
        for (fd, part) in [(1, b"a"), (5, b"b"), (1, b"c"), (6, b"d")] {
            assert_eq!(outputs.write(fd, part, keep(&mut writes)), Ok(()));
        }
        outputs.forget(6);
        assert_eq!(outputs.flush(keep(&mut writes)), Ok(()));
        assert_eq!(writes, [(1, b"ac".to_vec()), (5, b"b".to_vec())]);
    }

    #[test]
    fn a_failed_write_is_an_error_once_and_stops_no_other() {
        let (mut outputs, mut writes) = (OutputBuffers::new(), Writes::new());
        for fd in [1, 5] {
            assert_eq!(outputs.write(fd, b"a", keep(&mut writes)), Ok(()));
        }
        let mut tried = Vec::new();
        let result = outputs.flush(|fd, _| {
            tried.push(fd);
            if fd == 1 { Err("write on closed pipe".into()) } else { Ok(()) }
        });
        assert_eq!(result, Err("write on closed pipe".into()));
        assert_eq!(tried, [1, 5]);
        assert_eq!(outputs.flush(keep(&mut writes)), Ok(()));
        assert!(writes.is_empty());
    }

    #[test]
    fn a_write_fails_with_the_buffer_it_has_to_flush() {
        let (mut outputs, mut writes) = (OutputBuffers::new(), Writes::new());
        assert_eq!(outputs.write(1, &[b'x'; BLOCK_LEN], keep(&mut writes)), Ok(()));
        outputs.write(1, b"first", keep(&mut writes)).expect("it is written");
        writes.clear();
        let long = [b'y'; 2 * BLOCK_LEN];
        let mut tries = 0;
        let result = outputs.write(1, &long, |_, _| {
            tries += 1;
            Err("file system full".into())
        });
        assert_eq!((result, tries), (Err("file system full".into()), 1));
        assert_eq!(outputs.flush(keep(&mut writes)), Ok(()));
        assert!(writes.is_empty());
    }

    #[test]
    fn without_memory_nothing_is_lost() {
        for allocations in 0..2 {
            let mut outputs = OutputBuffers::new();
            let mut wrote = 0;
            let result = with_allocations(allocations, || {
                outputs.write(1, b"abc", |_, bytes| {
                    wrote += bytes.len();
                    Ok(())
                })
            });
            assert_eq!((result, wrote), (Ok(()), 3));
        }
    }
}
