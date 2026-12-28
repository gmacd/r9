//! Pipes: Plan 9's `pipe(2)` and its device.  A pipe is two connected
//! files, the ends `data` and `data1`, and each direction is a byte
//! stream: what one end writes the other reads.
//!
//! Everything a pipe knows about itself is one [`State`] under one
//! interrupt-masking lock: which ends are open, how many closes are still
//! to finish, and what each direction's ring holds.  Each step of a read, a
//! write or a close decides and acts in one hold of that lock.  The lock is
//! a leaf: its holders take no other lock, so a sleep condition, which runs
//! under the process table lock, may take it.  A waker changes the state
//! first and wakes after releasing the lock.
//!
//! A [`Rendez`] holds one sleeper, so the readers of a direction take turns
//! on a sleeping lock held for a whole read, its sleep included, and the
//! writers on another held for a whole write, which also keeps a write's
//! bytes together.  The sleeps and the waits for a turn can be interrupted.  A read
//! that is interrupted, while it waits for its turn, for data, or before it takes data
//! that is there, takes nothing: the data stays for the next.  What a read has taken
//! goes with the process when a kill comes after.  A write that has room does not sleep
//! and is not interrupted.
//!
//! The pipes are a fixed table of [`NPIPES`], so making one allocates no
//! ring and running out is an error, [`dev::ERR_NOMEM`].  The rings are a
//! static of their own, all zero, so they are in `.bss` and not in `.data`.
//!
//! The device is reached only through the `pipe` call: no walk reaches it.

use core::cell::UnsafeCell;

use alloc::sync::Arc;

use crate::chan::{Chan, Qid};
use crate::dev::{self, Connection, Dev};
use crate::mcslock::IrqLock;
use crate::proc::note;
use crate::qlock::QLock;
use crate::sleep::{Rendez, Wait};
use crate::syscall::IOUNIT;

/// The error string a write to an end whose other end is closed fails
/// with.
pub const ERR_CLOSED: &str = "write on closed pipe";

/// The number of pipes in the table.
pub const NPIPES: usize = 32;

/// The names of the two ends.
const NAMES: [&str; 2] = ["data", "data1"];

/// The paths of the two ends, as `fd2path` gives them.
const PATHS: [&str; 2] = ["#|/data", "#|/data1"];

/// The pipe device.
pub struct Pipes;

/// The bytes a ring has room for.  Only
/// [`offer_spare`](Connection::offer_spare) fills more than [`IOUNIT`] of them.
const RING_LEN: usize = IOUNIT + dev::SPARE;

static PIPES: [Pipe; NPIPES] = [const { Pipe::new() }; NPIPES];

static RINGS: [[Ring; 2]; NPIPES] =
    [const { [const { Ring(UnsafeCell::new([0; RING_LEN])) }; 2] }; NPIPES];

/// The bytes of one direction of one pipe, reached only through
/// [`End::with_ring`].
struct Ring(UnsafeCell<[u8; RING_LEN]>);

// SAFETY: `End::with_ring` is the only access, and it holds the lock of the
// pipe the ring belongs to for as long as the reference lives.
unsafe impl Sync for Ring {}

/// One slot of the table.  `queues[e]` and `fills[e]` are the direction end
/// `e` writes and the other end reads.
struct Pipe {
    state: IrqLock<State>,
    queues: [Queue; 2],
}

/// What a pipe's lock guards.  `ends` counts the ends whose close has not
/// finished; the slot is free when it is zero.  `generation` counts the
/// pipes the slot has held.
struct State {
    generation: u64,
    ends: usize,
    open: [bool; 2],
    fills: [Fill; 2],
}

/// Which bytes of a ring are waiting to be read: `len` of them from `head`,
/// wrapping at the ring's end.
#[derive(Clone, Copy)]
struct Fill {
    head: usize,
    len: usize,
}

/// Where the two sides of one direction wait: a reader for data and a
/// writer for space, each after its turn on the side's lock.
struct Queue {
    data: Rendez,
    space: Rendez,
    readers: QLock<()>,
    writers: QLock<()>,
}

impl Pipe {
    /// A free slot.
    const fn new() -> Pipe {
        Pipe {
            state: IrqLock::new(
                "pipe",
                State {
                    generation: 0,
                    ends: 0,
                    open: [false; 2],
                    fills: [Fill { head: 0, len: 0 }; 2],
                },
            ),
            queues: [const {
                Queue {
                    data: Rendez::new(),
                    space: Rendez::new(),
                    readers: QLock::new(()),
                    writers: QLock::new(()),
                }
            }; 2],
        }
    }

    /// Take the slot for a new pipe with both ends open and nothing in its
    /// rings, returning its generation, or `None` when the slot is in use.
    fn take(&self) -> Option<u64> {
        self.state.with(|state| {
            if state.ends != 0 {
                return None;
            }
            *state = State {
                generation: state.generation + 1,
                ends: 2,
                open: [true; 2],
                fills: [Fill { head: 0, len: 0 }; 2],
            };
            Some(state.generation)
        })
    }
}

/// One end of a pipe in use: the slot in [`PIPES`] and which end, 0 for
/// `data` and 1 for `data1`.
#[derive(Clone, Copy)]
struct End {
    slot: usize,
    end: usize,
}

impl End {
    /// The end `chan` names.
    fn of(chan: &Chan) -> End {
        let n = (chan.qid().path % (2 * NPIPES as u64)) as usize;
        End { slot: n / 2, end: n % 2 }
    }

    /// The qid of this end in the slot's pipe number `generation`: no two
    /// ends, of one pipe or of two pipes in one slot, share a path.
    fn qid(self, generation: u64) -> Qid {
        let path = generation * 2 * NPIPES as u64 + (2 * self.slot + self.end) as u64;
        Qid { path, version: 0, ty: 0 }
    }

    /// The other end's number.
    fn peer(self) -> usize {
        1 - self.end
    }

    /// The slot this end is in.
    fn pipe(self) -> &'static Pipe {
        &PIPES[self.slot]
    }

    /// Run `f` with the pipe's state.
    fn with<R>(self, f: impl FnOnce(&mut State) -> R) -> R {
        self.pipe().state.with(f)
    }

    /// Run `f` with the pipe's state and the ring end `from` writes.
    fn with_ring<R>(self, from: usize, f: impl FnOnce(&mut State, &mut [u8; RING_LEN]) -> R) -> R {
        // SAFETY: the pipe's lock is held while `f` runs, and nothing else
        // makes a reference to the ring.
        self.with(|state| f(state, unsafe { &mut *RINGS[self.slot][from].0.get() }))
    }

    /// Take up to `buf.len()` of the bytes waiting for this end, or `None`
    /// when it must wait for some.  Zero is the end of the file: nothing is
    /// waiting and an end is closed.
    fn take(self, buf: &mut [u8]) -> Option<usize> {
        self.with_ring(self.peer(), |state, ring| {
            let fill = &mut state.fills[self.peer()];
            if fill.len == 0 && state.open == [true; 2] {
                return None;
            }
            let n = fill.len.min(buf.len());
            let first = n.min(RING_LEN - fill.head);
            buf[..first].copy_from_slice(&ring[fill.head..fill.head + first]);
            buf[first..n].copy_from_slice(&ring[..n - first]);
            fill.head = (fill.head + n) % RING_LEN;
            fill.len -= n;
            Some(n)
        })
    }

    /// Put as much of `buf` as there is room for in the ring for the other
    /// end, filling no more than `most` of it, or nothing when that is less than
    /// `least`, and return how much.  Fail when an end is closed.
    fn put(self, buf: &[u8], least: usize, most: usize) -> crate::Result<usize> {
        self.with_ring(self.end, |state, ring| {
            if state.open != [true; 2] {
                return Err(ERR_CLOSED);
            }
            let fill = &mut state.fills[self.end];
            let n = most.saturating_sub(fill.len).min(buf.len());
            if n < least {
                return Ok(0);
            }
            let at = (fill.head + fill.len) % RING_LEN;
            let first = n.min(RING_LEN - at);
            ring[at..at + first].copy_from_slice(&buf[..first]);
            ring[..n - first].copy_from_slice(&buf[first..n]);
            fill.len += n;
            Ok(n)
        })
    }

    /// Read what is waiting for this end, up to the length of `buf`, sleeping as
    /// `wait` says while there is nothing and the other end is open.  Fails when
    /// `may_take` does, which is asked each time before anything is taken.
    fn receive(
        self,
        buf: &mut [u8],
        wait: Wait,
        may_take: fn() -> crate::Result<()>,
    ) -> crate::Result<usize> {
        let queue = &self.pipe().queues[self.peer()];
        queue.readers.with_as(wait, |_| {
            loop {
                may_take()?;
                if let Some(n) = self.take(buf) {
                    queue.space.wakeup();
                    return Ok(n);
                }
                queue.data.sleep_as(wait, || {
                    self.with(|state| state.fills[self.peer()].len > 0 || state.open != [true; 2])
                })?;
            }
        })
    }

    /// Write as much of `buf` as [`put`](End::put) does, and at least `least` bytes,
    /// sleeping as `wait` says while there is no room and the other end is open.  The
    /// caller has its turn on `writers`.
    fn put_when_room(self, buf: &[u8], least: usize, wait: Wait) -> crate::Result<usize> {
        let queue = &self.pipe().queues[self.end];
        loop {
            let n = self.put(buf, least, IOUNIT)?;
            if n > 0 {
                queue.data.wakeup();
                return Ok(n);
            }
            queue.space.sleep_as(wait, || {
                self.with(|state| {
                    state.fills[self.end].len + least <= IOUNIT || state.open != [true; 2]
                })
            })?;
        }
    }

    /// Put the whole of `message` in the ring, filling no more than `most` of it,
    /// or nothing, and return which.
    fn put_whole(self, message: &[u8], most: usize) -> crate::Result<bool> {
        let is_whole = self.put(message, message.len(), most)? == message.len();
        if is_whole {
            self.pipe().queues[self.end].data.wakeup();
        }
        Ok(is_whole)
    }

    /// Mark this end closed and wake all who sleep on the pipe.
    fn hang_up(self) {
        self.with(|state| state.open[self.end] = false);
        for queue in &self.pipe().queues {
            queue.data.wakeup();
            queue.space.wakeup();
        }
    }
}

impl Connection for Pipes {
    fn receive(&self, chan: &Chan, buf: &mut [u8], wait: Wait) -> crate::Result<usize> {
        End::of(chan).receive(buf, wait, || Ok(()))
    }

    fn send(&self, chan: &Chan, message: &[u8], wait: Wait) -> crate::Result<()> {
        let end = End::of(chan);
        let writers = &end.pipe().queues[end.end].writers;
        writers.with_as(wait, |_| end.put_when_room(message, message.len(), wait)).map(|_| ())
    }

    fn offer(&self, chan: &Chan, message: &[u8]) -> crate::Result<bool> {
        let end = End::of(chan);
        let writers = &end.pipe().queues[end.end].writers;
        let put = writers.try_with(|_| end.put_whole(message, IOUNIT));
        Ok(put.transpose()? == Some(true))
    }

    fn offer_spare(&self, chan: &Chan, message: &[u8]) -> crate::Result<bool> {
        End::of(chan).put_whole(message, RING_LEN)
    }

    fn hang_up(&self, chan: &Chan) {
        End::of(chan).hang_up();
    }
}

impl Dev for Pipes {
    /// Read what is waiting, up to the request, sleeping while there is
    /// nothing and the other end is open.  Zero once the other end has
    /// closed and its last byte has been read.  An interrupted read has taken
    /// nothing.
    fn read(&self, chan: &Chan, _offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        End::of(chan).receive(buf, Wait::Interruptible, crate::proc::check_interrupted)
    }

    /// Write all of `buf`, sleeping while the ring is full and the other
    /// end is open.  When the other end is closed the write fails with
    /// [`ERR_CLOSED`], or returns the count that went in before the close, and
    /// likewise when the sleep is interrupted.  A process whose write fails for the
    /// other end's close is also sent a note.
    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        let end = End::of(chan);
        let written = end.pipe().queues[end.end].writers.with_interruptible(|_| {
            let mut written = 0;
            while written < buf.len() {
                match end.put_when_room(&buf[written..], 1, Wait::Interruptible) {
                    Ok(n) => written += n,
                    Err(_) if written > 0 => break,
                    Err(err) => return Err(err),
                }
            }
            Ok(written)
        });
        if written == Err(ERR_CLOSED) {
            note::post_own(&note::CLOSED_PIPE);
        }
        written
    }

    fn connection(&self) -> Option<&dyn Connection> {
        Some(self)
    }

    /// Close an end and wake the other end's reader and writer.  Giving up
    /// the end's share of the slot is the last access to it, so the slot
    /// cannot be taken again while a close still uses it.
    fn close(&self, chan: &Chan) -> crate::Result<()> {
        let end = End::of(chan);
        end.hang_up();
        end.with(|state| state.ends -= 1);
        Ok(())
    }

    /// An end is for the processes that hold it.
    fn perm(&self, _qid: Qid) -> u32 {
        0o600
    }

    /// The stat record of an end: its length is the bytes waiting for it.
    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let end = End::of(chan);
        let len = end.with(|state| state.fills[end.peer()].len);
        dev::record_with_len(dev::PIPE, chan.qid(), NAMES[end.end], len as u64).encode(buf)
    }
}

/// Make a pipe and return a Chan on each end, both open for reading and
/// writing as in Plan 9, or [`dev::ERR_NOMEM`] when every slot is in use or
/// there is no memory for a Chan.  Dropping a Chan closes its end, and so does
/// failing to make it, so both are tried before either error is returned.
pub fn make() -> crate::Result<(Arc<Chan>, Arc<Chan>)> {
    let (slot, generation) = PIPES
        .iter()
        .enumerate()
        .find_map(|(slot, pipe)| Some((slot, pipe.take()?)))
        .ok_or(dev::ERR_NOMEM)?;
    let chan = |end: usize| {
        let qid = End { slot, end }.qid(generation);
        Chan::new_open(dev::PIPE, qid, PATHS[end].as_bytes(), crate::syscall::ORDWR)
    };
    let (a, b) = (chan(0), chan(1));
    Ok((a?, b?))
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::Ordering;

    use alloc::rc::Rc;
    use alloc::sync::Arc;
    use alloc::vec::Vec;
    use std::cell::{Cell, RefCell};
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
    use std::sync::MutexGuard;
    use std::sync::mpsc::channel;

    use super::{ERR_CLOSED, IOUNIT, NPIPES};
    use crate::arch::preempt_after;
    use crate::chan::Chan;
    use crate::dev;
    use crate::mach::mach;
    use crate::proc::{
        Pid, State, kill_for_test, kproc, lock_for_test, reset_for_test, with_table,
    };
    use crate::sleep::Wait;

    /// The processes of a test.
    const A: Pid = 1;
    const B: Pid = 2;
    const C: Pid = 3;

    /// The table lock, and a fresh process table holding the processes of a
    /// test, with [`A`] running.
    fn setup() -> MutexGuard<'static, ()> {
        let guard = lock_for_test();
        fresh_processes();
        guard
    }

    fn fresh_processes() {
        reset_for_test();
        assert_eq!(kproc("a", |_| {}, 0), A);
        assert_eq!(kproc("b", |_| {}, 0), B);
        assert_eq!(kproc("c", |_| {}, 0), C);
        run(A);
    }

    /// Make `pid` this CPU's running process, as the scheduler does.
    fn run(pid: Pid) {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("the process has a slot");
            table.procs[idx].state = State::Running;
        });
        mach().current.store(pid, Ordering::Relaxed);
    }

    fn state_of(pid: Pid) -> State {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("the process has a slot");
            table.procs[idx].state
        })
    }

    /// Run `f` as [`B`] where [`A`] was cut into, and hand the CPU back to
    /// [`A`].  An [`A`] that was going to sleep must have been woken.
    fn as_b(f: impl FnOnce()) {
        run(B);
        f();
        assert_ne!(state_of(A), State::Sleeping, "a wakeup was lost");
        mach().current.store(A, Ordering::Relaxed);
    }

    /// Run `case` with the other process cutting in at the first point where
    /// interrupts come back on, then at the second, and so on until the
    /// operation has no more such points.  `case` returns whether the cut
    /// came at the point asked for.
    fn at_every_cut(case: impl Fn(usize) -> bool) {
        for after in 0.. {
            fresh_processes();
            if !case(after) {
                assert!(after > 2, "the operation was hardly cut");
                return;
            }
        }
    }

    fn write(chan: &Chan, bytes: &[u8]) -> crate::Result<usize> {
        dev::write(chan, 0, bytes)
    }

    /// One read of at most `max` bytes.
    fn read(chan: &Chan, max: usize) -> Vec<u8> {
        let mut buf = [0; IOUNIT];
        let n = dev::read(chan, 0, &mut buf[..max]).expect("the read");
        buf[..n].to_vec()
    }

    /// The length the stat of `chan` gives.
    fn length(chan: &Chan) -> u64 {
        let mut buf = [0; dev::RECORD_MAX];
        let n = dev::stat(chan, &mut buf).expect("the stat");
        ninep::Stat::decode(&buf[..n]).expect("the record").length
    }

    /// The number of slots free, found by taking them all and giving them
    /// back.
    fn free_slots() -> usize {
        let pipes: Vec<_> = core::iter::from_fn(|| super::make().ok()).take(NPIPES + 1).collect();
        pipes.len()
    }

    /// Both directions are streams of their own: reads take what is there up
    /// to the request, a full ring gives all it holds, and the stat's length
    /// follows.
    #[test]
    fn a_ring_gives_back_what_it_took() {
        let _guard = setup();
        let (a, b) = super::make().expect("a free slot");

        assert_eq!(write(&a, &[b'a'; IOUNIT - 3]), Ok(IOUNIT - 3));
        assert_eq!(write(&a, b"bbb"), Ok(3));
        assert_eq!(write(&b, b"back"), Ok(4));
        assert_eq!((length(&a), length(&b)), (4, IOUNIT as u64));

        assert_eq!(read(&b, 5), [b'a'; 5]);
        assert_eq!(write(&a, b"ccccc"), Ok(5));
        let all = read(&b, IOUNIT);
        assert_eq!(all.len(), IOUNIT);
        assert!(all[..IOUNIT - 8].iter().all(|&byte| byte == b'a'));
        assert_eq!(&all[IOUNIT - 8..], b"bbbccccc");
        assert_eq!(read(&a, 16), b"back");
        assert_eq!((length(&a), length(&b)), (0, 0));
    }

    /// Bytes that straddle the ring's end come back in order.
    #[test]
    fn a_ring_wraps() {
        let _guard = setup();
        let (a, b) = super::make().expect("a free slot");
        for round in 0..40 {
            let chunk: [u8; 1000] = core::array::from_fn(|i| ((round * 1000 + i) % 251) as u8);
            assert_eq!(write(&a, &chunk), Ok(chunk.len()));
            assert_eq!(read(&b, 300), chunk[..300]);
            assert_eq!(read(&b, IOUNIT), chunk[300..]);
        }
    }

    /// After the other end closes, a read gives the bytes left and then the
    /// end of the file, and a write fails.
    #[test]
    fn a_closed_end_is_seen_by_the_other() {
        let _guard = setup();
        let (a, b) = super::make().expect("a free slot");
        assert_eq!(write(&a, b"left"), Ok(4));
        drop(a);
        assert_eq!(read(&b, 3), b"lef");
        assert_eq!(read(&b, 3), b"t");
        assert_eq!(read(&b, 3), b"");
        assert_eq!(read(&b, 3), b"");
        assert_eq!(write(&b, b"x"), Err(ERR_CLOSED));
    }

    /// The table holds [`NPIPES`] pipes, one more is an error, and a pipe
    /// closed gives its slot back.
    #[test]
    fn the_table_runs_out_and_recovers() {
        let _guard = setup();
        assert_eq!(free_slots(), NPIPES);
        let pipes: Vec<_> = (0..NPIPES).map(|_| super::make().expect("a free slot")).collect();
        assert_eq!(super::make().err(), Some(dev::ERR_NOMEM));
        drop(pipes);
        assert_eq!(free_slots(), NPIPES);
    }

    /// The two ends, and pipes that take the same slot in turn, have paths
    /// of their own, a plain file's type, and Plan 9's names.
    #[test]
    fn qids_are_not_reused() {
        let _guard = setup();
        let mut paths = Vec::new();
        for _ in 0..3 {
            let (a, b) = super::make().expect("a free slot");
            assert_eq!((a.qid().ty, b.qid().ty), (0, 0));
            assert_eq!((a.name(), b.name()), (&b"#|/data"[..], &b"#|/data1"[..]));
            paths.extend([a.qid().path, b.qid().path]);
        }
        paths.sort();
        paths.dedup();
        assert_eq!(paths.len(), 6);
    }

    /// A write that cuts into a read loses, repeats and reorders nothing.
    #[test]
    fn a_read_cut_by_a_write_keeps_the_stream() {
        let _guard = setup();
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            write(&a, b"hello").expect("the write");
            let writer = Arc::clone(&a);
            let other = move || as_b(|| assert_eq!(write(&writer, b"abc"), Ok(3)));
            let (mut got, cut) = preempt_after(after, other, || read(&b, 16));
            run(A);
            assert_eq!(got.len() as u64 + length(&b), 8);
            drop(a);
            got.extend(read(&b, 16));
            assert_eq!(got, b"helloabc");
            assert_eq!(read(&b, 16), b"");
            cut
        });
    }

    /// A read that cuts into a write loses, repeats and reorders nothing.
    #[test]
    fn a_write_cut_by_a_read_keeps_the_stream() {
        let _guard = setup();
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            write(&a, b"hello").expect("the write");
            let got = Rc::new(RefCell::new(Vec::new()));
            let (reader, sink) = (Arc::clone(&b), Rc::clone(&got));
            let other = move || as_b(|| *sink.borrow_mut() = read(&reader, 16));
            let (wrote, cut) = preempt_after(after, other, || write(&a, b"abc"));
            assert_eq!(wrote, Ok(3));
            run(A);
            let mut got = got.take();
            assert_eq!(got.len() as u64 + length(&b), 8);
            drop(a);
            got.extend(read(&b, 16));
            assert_eq!(got, b"helloabc");
            assert_eq!(read(&b, 16), b"");
            cut
        });
    }

    /// A read of an empty pipe that a write and a close cut into gives the
    /// bytes, not the end of the file, wherever they land.
    #[test]
    fn bytes_come_before_the_end_of_the_file() {
        let _guard = setup();
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            let other = move || {
                as_b(|| {
                    assert_eq!(write(&a, b"last"), Ok(4));
                    drop(a);
                })
            };
            let (got, cut) = preempt_after(after, other, || read(&b, 16));
            run(A);
            assert_eq!(got, b"last");
            assert_eq!(read(&b, 16), b"");
            cut
        });
    }

    /// A read of an empty pipe ends when the other end closes, wherever the
    /// close lands.
    #[test]
    fn a_close_ends_a_waiting_read() {
        let _guard = setup();
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            let (got, cut) = preempt_after(after, move || as_b(|| drop(a)), || read(&b, 16));
            assert_eq!(got, b"");
            cut
        });
    }

    /// A write to a full pipe goes on when a read makes room, and fails when
    /// the other end closes, wherever they land.
    #[test]
    fn a_waiting_write_sees_room_and_the_close() {
        let _guard = setup();
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            write(&a, &[b'f'; IOUNIT]).expect("the fill");
            let reader = Arc::clone(&b);
            let other = move || as_b(|| assert_eq!(read(&reader, 8), [b'f'; 8]));
            let (wrote, cut) = preempt_after(after, other, || write(&a, b"more"));
            assert_eq!(wrote, Ok(4));
            run(A);
            assert!(read(&b, IOUNIT).ends_with(b"ffmore"));
            cut
        });
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            write(&a, &[b'f'; IOUNIT]).expect("the fill");
            let other = move || as_b(|| drop(b));
            let (wrote, cut) = preempt_after(after, other, || write(&a, b"more"));
            assert_eq!(wrote, Err(ERR_CLOSED));
            cut
        });
    }

    /// An offered message goes in whole or not at all, and never into the middle of
    /// another writer's.
    #[test]
    fn an_offer_is_whole_or_nothing() {
        let _guard = setup();
        let (a, b) = super::make().expect("a free slot");
        let offer = |bytes: &[u8]| dev::connection(&a).expect("a pipe").offer(&a, bytes);
        write(&a, &[b'f'; IOUNIT - 4]).expect("the fill");
        assert_eq!(offer(b"12345"), Ok(false));
        assert_eq!(length(&b), IOUNIT as u64 - 4);
        assert_eq!(offer(b"1234"), Ok(true));
        assert_eq!(offer(b"5"), Ok(false));
        assert!(read(&b, IOUNIT).ends_with(b"ff1234"));

        write(&a, &[b'f'; IOUNIT - 2]).expect("the fill");
        let (ours, theirs) = (Arc::clone(&a), Arc::clone(&b));
        let other = move || {
            as_b(|| {
                assert_eq!(read(&theirs, 100).len(), 100);
                let offered = dev::connection(&ours).expect("a pipe").offer(&ours, b"no");
                assert_eq!(offered, Ok(false));
            })
        };
        assert_eq!(preempt_after(usize::MAX, other, || write(&a, b"more")).0, Ok(4));
        run(A);
        assert!(read(&b, IOUNIT).ends_with(b"ffmore"));
        drop(b);
        assert_eq!(offer(b"x"), Err(ERR_CLOSED));
    }

    /// A pipe hung up at one end is closed for both, a read of either that sleeps
    /// is woken, and the close of the end still frees the slot once.
    #[test]
    fn a_hang_up_ends_both_directions() {
        let _guard = setup();
        let free = free_slots();
        for own_end in [true, false] {
            at_every_cut(|after| {
                let (a, b) = super::make().expect("a free slot");
                let end = Arc::clone(&a);
                let other = move || as_b(|| dev::connection(&end).expect("a pipe").hang_up(&end));
                let waiting = if own_end { &a } else { &b };
                let (got, cut) = preempt_after(after, other, || read(waiting, 8));
                assert_eq!(got, b"");
                run(A);
                assert_eq!([&a, &b].map(|chan| write(chan, b"x")), [Err(ERR_CLOSED); 2]);
                cut
            });
        }
        assert_eq!(free_slots(), free);
    }

    /// Two ends that close at once free the slot once.  One close stops at
    /// each of its cuts on a thread of its own; the other runs up to each of
    /// its cuts, where the first goes on to its end and a new pipe is made;
    /// then the other goes on, and must leave the new pipe's slot taken.
    #[test]
    fn two_closes_free_the_slot_once() {
        let _guard = setup();
        for stop in (0..).step_by(if cfg!(miri) { 10 } else { 1 }) {
            let stopped = Rc::new(Cell::new(false));
            at_every_cut(|after| {
                let (a, b) = super::make().expect("a free slot");
                let (at_cut, reached) = channel();
                let (go_on, resumed) = channel();
                let first = std::thread::spawn(move || {
                    let wait = move || {
                        at_cut.send(()).expect("the test listens");
                        resumed.recv().expect("the test goes on");
                    };
                    preempt_after(stop, wait, move || drop(b)).1
                });
                reached.recv().expect("the first close stops");
                let made = Rc::new(RefCell::new(None));
                let (sink, first_stopped) = (Rc::clone(&made), Rc::clone(&stopped));
                let other = move || {
                    go_on.send(()).expect("the first close waits");
                    first_stopped.set(first.join().expect("the first close ends"));
                    *sink.borrow_mut() = Some(super::make().expect("a free slot"));
                };
                let ((), cut) = preempt_after(after, other, move || drop(a));
                assert_eq!(free_slots(), NPIPES - 1);
                made.take();
                assert_eq!(free_slots(), NPIPES);
                cut
            });
            if !stopped.get() {
                return;
            }
        }
    }

    /// A pipe made while the last close of another runs shares nothing with
    /// it: what is written to the new pipe stays in it, and the old slot
    /// comes back.
    #[test]
    fn a_close_does_not_touch_the_slot_it_freed() {
        let _guard = setup();
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            drop(b);
            let made = Rc::new(RefCell::new(None));
            let sink = Rc::clone(&made);
            let other = move || {
                as_b(|| {
                    let (c, d) = super::make().expect("a free slot");
                    assert_eq!(write(&c, b"new"), Ok(3));
                    assert_eq!(write(&d, b"old"), Ok(3));
                    *sink.borrow_mut() = Some((c, d));
                })
            };
            let ((), cut) = preempt_after(after, other, move || drop(a));
            run(A);
            if let Some((c, d)) = made.take() {
                assert_eq!((length(&c), length(&d)), (3, 3));
                assert_eq!((read(&c, 8), read(&d, 8)), (b"old".to_vec(), b"new".to_vec()));
            }
            assert_eq!(free_slots(), NPIPES);
            cut
        });
    }

    /// What a process that has switched out unwinds with, so that the test
    /// goes on without it.
    struct SwitchedOut;

    /// A second reader waits for its turn while the first sleeps in its
    /// read, and reads after it.  The second is unwound where it switched
    /// out, and its next read takes up the place it kept in the queue.
    #[test]
    fn a_second_reader_waits_its_turn() {
        let _guard = setup();
        let (a, b) = super::make().expect("a free slot");
        let (writer, second) = (Arc::clone(&a), Arc::clone(&b));
        let other = move || {
            run(B);
            let switched_out = || resume_unwind(std::boxed::Box::new(SwitchedOut));
            let blocked = catch_unwind(AssertUnwindSafe(|| {
                preempt_after(usize::MAX, switched_out, || read(&second, 1))
            }));
            let payload = blocked.err().expect("the second reader blocks");
            assert!(payload.is::<SwitchedOut>(), "the second reader panicked");
            assert_eq!((state_of(A), state_of(B)), (State::Sleeping, State::Sleeping));
            run(C);
            assert_eq!(write(&writer, b"12"), Ok(2));
            assert_eq!((state_of(A), state_of(B)), (State::Ready, State::Sleeping));
        };
        let (got, _) = preempt_after(usize::MAX, other, || read(&b, 1));
        assert_eq!(got, b"1");
        assert_eq!(state_of(B), State::Ready);
        run(B);
        assert_eq!(read(&b, 1), b"2");
    }

    /// A pipe whose Chans find no memory is not made, and gives its slot back.
    #[test]
    fn a_pipe_without_memory_gives_its_slot_back() {
        let _guard = setup();
        for allocations in [0, 1] {
            let made = crate::testalloc::with_allocations(allocations, super::make);
            assert_eq!(made.err(), Some(dev::ERR_NOMEM));
            assert_eq!(free_slots(), NPIPES);
        }
    }

    /// Kill [`A`] where it was cut into, and let it go on.
    fn kill_a() {
        kill_for_test(A);
        assert_ne!(state_of(A), State::Sleeping, "it sleeps on");
        run(A);
    }

    /// Whether anybody waits on `chan`'s pipe or holds a turn on it.
    fn is_idle(chan: &Chan) -> bool {
        super::End::of(chan).pipe().queues.iter().all(|queue| {
            !queue.data.is_sleeping()
                && !queue.space.is_sleeping()
                && !queue.readers.is_held()
                && !queue.writers.is_held()
        })
    }

    /// A read of an empty pipe that is interrupted at any point fails, has taken
    /// nothing, and leaves its turn to the next reader.
    #[test]
    fn an_interrupted_read_takes_nothing() {
        let _guard = setup();
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            let (got, cut) = preempt_after(after, kill_a, || dev::read(&b, 0, &mut [0; 8]));
            run(A);
            assert_eq!(got, Err(dev::ERR_INTERRUPTED));
            assert!(is_idle(&a));
            assert_eq!(write(&a, b"kept"), Ok(4));
            assert_eq!(dev::read(&b, 0, &mut [0; 8]), Err(dev::ERR_INTERRUPTED));
            as_b(|| assert_eq!(read(&b, 8), b"kept"));
            cut
        });
    }

    /// A write to a full pipe that is interrupted at any point fails when nothing went
    /// in, and otherwise gives the count that did.
    #[test]
    fn an_interrupted_write_says_what_went_in() {
        let _guard = setup();
        for room in [0, 3] {
            at_every_cut(|after| {
                let (a, b) = super::make().expect("a free slot");
                write(&a, &std::vec![b'f'; IOUNIT - room]).expect("the fill");
                let (wrote, cut) = preempt_after(after, kill_a, || write(&a, b"more"));
                run(A);
                assert_eq!(wrote, if room == 0 { Err(dev::ERR_INTERRUPTED) } else { Ok(room) });
                assert!(is_idle(&a));
                assert_eq!(length(&b), IOUNIT as u64);
                cut
            });
        }
    }

    /// A message is sent whole once there is room for all of it, and one that is
    /// interrupted at any point before is not in the pipe at all.
    #[test]
    fn an_interrupted_message_is_not_sent() {
        let _guard = setup();
        let send = |chan: &Chan| {
            dev::connection(chan).expect("a pipe").send(chan, b"message", Wait::Interruptible)
        };
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            write(&a, &[b'f'; IOUNIT - 6]).expect("the fill");
            let (sent, cut) = preempt_after(after, kill_a, || send(&a));
            run(A);
            assert_eq!(sent, Err(dev::ERR_INTERRUPTED));
            assert!(is_idle(&a));
            assert_eq!(length(&b), IOUNIT as u64 - 6);
            cut
        });
        at_every_cut(|after| {
            let (a, b) = super::make().expect("a free slot");
            write(&a, &[b'f'; IOUNIT - 6]).expect("the fill");
            let reader = Arc::clone(&b);
            let other = move || as_b(|| assert_eq!(read(&reader, 1), b"f"));
            let (sent, cut) = preempt_after(after, other, || send(&a));
            run(A);
            assert_eq!(sent, Ok(()));
            assert!(read(&b, IOUNIT).ends_with(b"ffmessage"));
            cut
        });
    }

    /// The spare room takes a message when there is no other, and while a writer
    /// waits, and what is in it is read in its place.
    #[test]
    fn the_spare_room_is_for_who_must_not_wait() {
        let _guard = setup();
        let spare = |chan: &Chan, message: &[u8]| {
            dev::connection(chan).expect("a pipe").offer_spare(chan, message)
        };
        let (a, b) = super::make().expect("a free slot");
        write(&a, &[b'f'; IOUNIT]).expect("the fill");
        let (ours, theirs) = (Arc::clone(&a), Arc::clone(&b));
        let other = move || {
            as_b(|| {
                assert_eq!(spare(&ours, &[b's'; dev::SPARE]), Ok(true));
                assert_eq!(spare(&ours, b"x"), Ok(false));
                assert_eq!(read(&theirs, IOUNIT), [b'f'; IOUNIT]);
            })
        };
        assert_eq!(preempt_after(usize::MAX, other, || write(&a, b"more")).0, Ok(4));
        run(A);
        assert_eq!(read(&b, dev::SPARE), [b's'; dev::SPARE]);
        assert_eq!(read(&b, 8), b"more");
        drop(b);
        assert_eq!(spare(&a, b"x"), Err(ERR_CLOSED));
    }

    /// A read that is not to be interrupted goes on after a kill until there is
    /// something.
    #[test]
    fn a_read_can_ignore_a_kill() {
        let _guard = setup();
        let (a, b) = super::make().expect("a free slot");
        kill_for_test(A);
        let writer = Arc::clone(&a);
        let other = move || {
            kill_for_test(A);
            assert_eq!(state_of(A), State::Sleeping);
            as_b(|| assert_eq!(write(&writer, b"x"), Ok(1)));
        };
        let mut buf = [0; 4];
        let receive = || super::End::of(&b).receive(&mut buf, Wait::Uninterrupted, || Ok(()));
        assert_eq!(preempt_after(usize::MAX, other, receive).0, Ok(1));
    }

    /// A reader or a writer killed at any point while another has its turn fails, has
    /// moved nothing, and leaves the turn alone.
    #[test]
    fn a_queued_process_is_interrupted() {
        let _guard = setup();
        for is_read in [true, false] {
            for after in 0.. {
                fresh_processes();
                let (a, b) = super::make().expect("a free slot");
                write(&a, b"there").expect("there is room");
                let queue = &super::End::of(&a).pipe().queues[0];
                let turns = if is_read { &queue.readers } else { &queue.writers };
                let act = || {
                    if is_read { dev::read(&b, 0, &mut [0; 8]) } else { write(&a, b"more") }
                };
                let (result, cut) = turns.with(|_| preempt_after(after, kill_a, act));
                assert_eq!(result, Err(dev::ERR_INTERRUPTED));
                assert!(is_idle(&a));
                run(B);
                assert_eq!(read(&b, 8), b"there");
                if !cut {
                    assert!(after > 0);
                    break;
                }
            }
        }
    }
}
