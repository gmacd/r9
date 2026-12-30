//! The sound device `#A`: Plan 9's `audio(3)`, a directory with three files.  A machine that
//! can play sound gives the device an [`Output`] with [`Audio::register`].
//!
//! - `audio` takes samples: 16 bits with a sign, the low byte first, left and right in turn, at
//!   the speed that `volume` tells.  They wait in a buffer until they are played, and a write
//!   waits for room.  A write holds whole frames, a left and a right sample each.  One program at
//!   a time has the file open.  What it wrote is still played after it closes.
//! - `volume` reads as `audio out left 100 right 100` and `speed 48000`, a line each.  Writing
//!   `audio out 80`, `audio out left 80` or `audio out left 80 right 60` changes it.  0 is silent
//!   and 100 leaves the samples as they are.
//! - `audiostat` reads as `bufsize 32768 buffered 4096 offset 81920 time 5000000000`: the bytes the
//!   buffer holds at most and now, the bytes that were taken from it to be played, and
//!   the time that was, in nanoseconds of the clock of `/dev/time`'s ticks.  A second line, `gaps
//!   1`, has how often the buffer ran empty while `audio` was open.
//!
//! The output starts when `audio` is first opened and goes on with silence from then on, since a
//! display that plays the sound may take a while to begin.
//!
//! The lock of the state is taken by the output's interrupt handler.  Under it no other is taken.

use alloc::sync::Arc;

use crate::chan::{Chan, ERR_INUSE, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, ERR_UNSUPPORTED, Owner, Text};
use crate::mcslock::IrqLock;
use crate::qlock::QLock;
use crate::sleep::Rendez;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The error for opening `audio` on a machine that plays no sound.
pub const ERR_NOSOUND: &str = "no sound output";

/// A left and a right sample.
pub type Frame = [i16; 2];

/// The bytes of a frame in `audio`.
const FRAME_LEN: usize = size_of::<Frame>();

/// The frames that can wait to be played: 170 ms at 48 kHz.
pub const BUFFER_FRAMES: usize = 8192;

/// The frames that a write moves in one hold of the lock.
const CHUNK: usize = 256;

/// The loudest volume.
const LOUDEST: u32 = 100;

/// What plays sound.
pub trait Output: Sync {
    /// The frames that it plays in a second.
    fn rate(&self) -> u32;

    /// Start to play what [`Audio::play`] gives, for good.  It is called in a process, once, or
    /// again after it failed.
    fn start(&self) -> crate::Result<()>;
}

/// The sound device, and the machine's output if it has one.
pub struct Audio {
    state: IrqLock<State>,

    /// Whoever writes, or starts the output, has its turn.
    turn: QLock<()>,

    /// Where the writer waits for room.
    room: Rendez,
}

/// The machine's sound, which the device serves.
pub static AUDIO: Audio = Audio::new();

struct State {
    output: Option<&'static dyn Output>,
    has_started: bool,
    is_open: bool,
    volume: [u32; 2],

    /// The frames that wait: `len` of them from `first` on, and then from the start again.
    buffer: [Frame; BUFFER_FRAMES],
    first: usize,
    len: usize,

    /// The frames that were played, and when the output last asked for some.
    played: u64,
    time: u64,
    gaps: u64,

    /// The buffer has not run empty since the last write.
    is_flowing: bool,
}

impl State {
    /// Put as much of `bytes` in the buffer as there is room for, and return how much.
    fn add(&mut self, bytes: &[u8]) -> usize {
        let (frames, _) = bytes.as_chunks::<FRAME_LEN>();
        let count = frames.len().min(BUFFER_FRAMES - self.len);
        for [a, b, c, d] in &frames[..count] {
            let at = (self.first + self.len) % BUFFER_FRAMES;
            self.buffer[at] = [i16::from_le_bytes([*a, *b]), i16::from_le_bytes([*c, *d])];
            self.len += 1;
        }
        self.is_flowing |= count > 0;
        count * FRAME_LEN
    }

    /// Move the next frames to `frames`, and silence once there are none.
    fn take(&mut self, frames: &mut [Frame]) {
        let count = frames.len().min(self.len);
        let gains = self.volume.map(gain);
        let (sound, silence) = frames.split_at_mut(count);
        for frame in sound {
            let [left, right] = self.buffer[self.first];
            *frame = [scale(left, gains[0]), scale(right, gains[1])];
            self.first = (self.first + 1) % BUFFER_FRAMES;
        }
        silence.fill([0, 0]);
        self.len -= count;
        self.played += count as u64;
        self.time = crate::arch::monotonic_ns();
        if !silence.is_empty() && self.is_flowing {
            self.is_flowing = false;
            self.gaps += u64::from(self.is_open);
        }
    }
}

/// What samples are multiplied by at `volume`, in 65536ths.  Loudness is heard by ratios, which
/// the square comes near to.
fn gain(volume: u32) -> i32 {
    (volume * volume * 65536 / (LOUDEST * LOUDEST)) as i32
}

fn scale(sample: i16, gain: i32) -> i16 {
    ((i64::from(sample) * i64::from(gain)) >> 16) as i16
}

/// The volume that `message` asks for where it is `now`.
fn parse_volume(message: &[u8], now: [u32; 2]) -> crate::Result<[u32; 2]> {
    let message = core::str::from_utf8(message).map_err(|_| ERR_BADARG)?;
    let number = |word: &str| {
        word.parse().ok().filter(|volume| *volume <= LOUDEST && !word.starts_with('+'))
    };
    let mut words = message.split_ascii_whitespace();
    if words.next() != Some("audio") || words.next() != Some("out") {
        return Err(ERR_BADARG);
    }
    let mut volume = now;
    let mut word = words.next().ok_or(ERR_BADARG)?;
    if let Some(both) = number(word) {
        volume = [both; 2];
        return if words.next().is_none() { Ok(volume) } else { Err(ERR_BADARG) };
    }
    loop {
        let side = match word {
            "left" => 0,
            "right" => 1,
            _ => return Err(ERR_BADARG),
        };
        volume[side] = words.next().and_then(number).ok_or(ERR_BADARG)?;
        match words.next() {
            Some(next) => word = next,
            None => return Ok(volume),
        }
    }
}

const ROOT_PATH: u64 = 0;
const AUDIO_PATH: u64 = 1;
const VOLUME_PATH: u64 = 2;
const STAT_PATH: u64 = 3;

/// The files of the directory.
const CHILDREN: [(Qid, &str); 3] = [
    (Qid { path: AUDIO_PATH, version: 0, ty: 0 }, "audio"),
    (Qid { path: VOLUME_PATH, version: 0, ty: 0 }, "volume"),
    (Qid { path: STAT_PATH, version: 0, ty: 0 }, "audiostat"),
];

/// The most bytes that `volume` and `audiostat` read as.
const VOLUME_MAX: usize = "audio out left 100 right 100\nspeed 4294967295\n".len();
const STAT_MAX: usize = "bufsize  buffered  offset  time \ngaps \n".len() + 5 * 20;

/// The qid of the device's root.
pub fn root_qid() -> Qid {
    Qid { path: ROOT_PATH, version: 0, ty: QTDIR }
}

impl Audio {
    const fn new() -> Self {
        let state = State {
            output: None,
            has_started: false,
            is_open: false,
            volume: [LOUDEST; 2],
            buffer: [[0; 2]; BUFFER_FRAMES],
            first: 0,
            len: 0,
            played: 0,
            time: 0,
            gaps: 0,
            is_flowing: false,
        };
        Self { state: IrqLock::new("audio", state), turn: QLock::new(()), room: Rendez::new() }
    }

    /// Play sound by `output`.
    pub fn register(&self, output: &'static dyn Output) {
        self.state.with(|state| state.output = Some(output));
    }

    /// Give the output the next `frames` to play, and silence when there is no sound.  It is
    /// called by the output's interrupt handler.
    pub fn play(&self, frames: &mut [Frame]) {
        self.state.with(|state| state.take(frames));
        self.room.wakeup();
    }

    /// Count a gap if the output was so late that it repeated what it had.  It is called by the
    /// output's interrupt handler.
    pub fn count_late(&self) {
        self.state.with(|state| state.gaps += u64::from(state.is_open && state.is_flowing));
    }

    /// Take `audio` for one program, and start the output if that is still to do.
    fn claim(&self) -> crate::Result<()> {
        // Who has it open may keep the turn for long.
        if self.state.with(|state| state.is_open) {
            return Err(ERR_INUSE);
        }
        self.turn.with_interruptible(|()| {
            let (output, has_started) = self.state.with(|state| {
                let output = state.output.ok_or(ERR_NOSOUND)?;
                if state.is_open {
                    return Err(ERR_INUSE);
                }
                Ok((output, state.has_started))
            })?;
            if !has_started {
                output.start()?;
            }
            self.state.with(|state| {
                (state.has_started, state.is_open) = (true, true);
                // The end of what the last program left is no gap of this one's.
                state.is_flowing = false;
            });
            Ok(())
        })
    }

    /// Write all of `bytes`, and wait for room when there is none.  A note ends the wait, and
    /// then the count is what was written before, unless that is nothing.
    fn write_sound(&self, bytes: &[u8]) -> crate::Result<usize> {
        if !bytes.len().is_multiple_of(FRAME_LEN) {
            return Err(ERR_BADARG);
        }
        self.turn.with_interruptible(|()| {
            let mut done = 0;
            while done < bytes.len() {
                let end = bytes.len().min(done + CHUNK * FRAME_LEN);
                let added = self.state.with(|state| state.add(&bytes[done..end]));
                done += added;
                if added == 0 {
                    let has_room = || self.state.with(|state| state.len < BUFFER_FRAMES);
                    match self.room.sleep(has_room) {
                        Err(_) if done > 0 => break,
                        waited => waited?,
                    }
                }
            }
            Ok(done)
        })
    }

    fn volume_text(&self) -> Text<VOLUME_MAX> {
        let (output, [left, right]) = self.state.with(|state| (state.output, state.volume));
        match output {
            Some(output) => {
                let rate = output.rate();
                Text::format(format_args!("audio out left {left} right {right}\nspeed {rate}\n"))
            }
            None => Text::format(format_args!("")),
        }
    }

    fn stat_text(&self) -> Text<STAT_MAX> {
        let (len, played, time, gaps) =
            self.state.with(|state| (state.len, state.played, state.time, state.gaps));
        let size = BUFFER_FRAMES * FRAME_LEN;
        let (buffered, offset) = (len * FRAME_LEN, played * FRAME_LEN as u64);
        Text::format(format_args!(
            "bufsize {size} buffered {buffered} offset {offset} time {time}\ngaps {gaps}\n"
        ))
    }
}

impl Dev for Audio {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(ERR_BADSPEC) }
    }

    fn walk(&self, _dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        let found = CHILDREN.iter().find(|(_, name)| name.as_bytes() == elem);
        found.map(|(qid, _)| (*qid).into()).ok_or(ERR_NOENT)
    }

    fn owner(&self, _qid: Qid) -> Owner {
        Owner::Host
    }

    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        Ok(match qid.path {
            AUDIO_PATH => 0o220,
            VOLUME_PATH => 0o660,
            STAT_PATH => 0o444,
            _ => 0o555,
        })
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let name = match CHILDREN.iter().find(|(qid, _)| qid.path == chan.qid().path) {
            Some((_, name)) => name,
            None => {
                let name = crate::devroot::last_component(chan.name());
                core::str::from_utf8(name).map_err(|_| ERR_NOENT)?
            }
        };
        dev::record_of(dev::AUDIO, chan.qid(), name).encode(buf)
    }

    /// `OTRUNC` does nothing to the files, which have no length to cut.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        match (chan.qid().path, mode & !OTRUNC) {
            (AUDIO_PATH, OWRITE) => self.claim()?,
            (VOLUME_PATH, OREAD | OWRITE | ORDWR) | (STAT_PATH, OREAD) => {}
            (ROOT_PATH, _) => dev::open_directory(mode)?,
            _ => return Err(ERR_BADARG),
        }
        Ok(chan)
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if chan.qid().path == AUDIO_PATH {
            self.state.with(|state| state.is_open = false);
        }
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        match chan.qid().path {
            VOLUME_PATH => Ok(self.volume_text().read_at(offset, buf)),
            STAT_PATH => Ok(self.stat_text().read_at(offset, buf)),
            ROOT_PATH => dev::read_records(dev::AUDIO, offset, buf, &CHILDREN),
            _ => Err(ERR_UNSUPPORTED),
        }
    }

    /// Sound, or one message to `volume`, with or without a newline after it.  The offset means
    /// nothing.
    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        match chan.qid().path {
            AUDIO_PATH => self.write_sound(buf),
            VOLUME_PATH => self.state.with(|state| {
                state.output.ok_or(ERR_NOSOUND)?;
                state.volume = parse_volume(buf, state.volume)?;
                Ok(buf.len())
            }),
            _ => Err(ERR_UNSUPPORTED),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::preempt_after;
    use crate::mach::mach;
    use crate::proc::{self, kproc, lock_for_test, reset_for_test, with_table};
    use std::sync::atomic::{AtomicU32, Ordering};

    /// An output that counts its starts, of which the first fails when `is_shy`.
    struct Fake {
        starts: AtomicU32,
        is_shy: bool,
    }

    impl Output for Fake {
        fn rate(&self) -> u32 {
            48_000
        }

        fn start(&self) -> crate::Result<()> {
            let before = self.starts.fetch_add(1, Ordering::Relaxed);
            if self.is_shy && before == 0 { Err("not now") } else { Ok(()) }
        }
    }

    fn audio(is_shy: bool) -> (&'static Audio, &'static Fake) {
        let audio = Box::leak(Box::new(Audio::new()));
        let output = Box::leak(Box::new(Fake { starts: AtomicU32::new(0), is_shy }));
        audio.register(output);
        (audio, output)
    }

    /// A Chan of the file `name` that isn't open, so its drop runs no close.
    fn file(name: &str) -> Arc<Chan> {
        let (qid, _) = CHILDREN.iter().find(|(_, child)| *child == name).unwrap();
        Chan::new(dev::AUDIO, *qid, format!("/dev/{name}").as_bytes()).unwrap()
    }

    fn text(audio: &Audio, name: &str) -> String {
        let mut buf = [0; 200];
        let len = audio.read(&file(name), 0, &mut buf).unwrap();
        String::from_utf8(buf[..len].to_vec()).unwrap()
    }

    /// The bytes of `count` frames that count up from `from`, the right side negative.
    fn frames(from: i16, count: usize) -> Vec<u8> {
        let frames = (from..).take(count);
        frames.flat_map(|i| [i.to_le_bytes(), (-i).to_le_bytes()]).flatten().collect()
    }

    fn play<const N: usize>(audio: &Audio) -> [Frame; N] {
        let mut frames = [[99; 2]; N];
        audio.play(&mut frames);
        frames
    }

    /// The process table lock, with a process running, as a writer needs.
    fn with_process() -> std::sync::MutexGuard<'static, ()> {
        let guard = lock_for_test();
        fresh_process();
        guard
    }

    fn fresh_process() {
        reset_for_test();
        let pid = kproc("writer", |_| {}, 0);
        with_table(|table| {
            let index = table.slot_of(pid).unwrap();
            table.procs[index].state = proc::State::Running;
        });
        mach().current.store(pid, Ordering::Relaxed);
    }

    #[test]
    fn what_is_written_is_played_once_and_then_silence() {
        let _guard = with_process();
        let (audio, _) = audio(false);
        let sound = file("audio");
        assert_eq!(audio.write(&sound, 0, &frames(1, 5)), Ok(20));
        assert_eq!(play(audio), [[1, -1], [2, -2], [3, -3]]);
        assert_eq!(play(audio), [[4, -4], [5, -5], [0, 0], [0, 0]]);
        assert_eq!(play(audio), [[0, 0]]);
        for len in [1, 2, 3, 5, 1023] {
            assert_eq!(audio.write(&sound, 0, &vec![0; len]), Err(ERR_BADARG));
        }
        assert_eq!(audio.write(&sound, 0, &[]), Ok(0));
    }

    #[test]
    fn the_buffer_goes_round() {
        let _guard = with_process();
        let (audio, _) = audio(false);
        for round in 0..20 {
            let from = round * 1000;
            audio.write(&file("audio"), 0, &frames(from, 1000)).unwrap();
            let played: [Frame; 1000] = play(audio);
            assert!(played.iter().zip(from..).all(|(frame, i)| *frame == [i, -i]));
        }
    }

    #[test]
    fn a_write_waits_for_room_wherever_the_interrupt_comes() {
        let _guard = with_process();
        for after in 0.. {
            fresh_process();
            let (audio, _) = audio(false);
            let sound = file("audio");
            audio.write(&sound, 0, &frames(0, BUFFER_FRAMES - 100)).unwrap();
            let write = || audio.write(&sound, 0, &frames(8092, 600));
            let interrupt = || {
                assert_eq!(play::<700>(audio)[699], [699, -699]);
            };
            let (written, is_cut) = preempt_after(after, interrupt, write);
            assert_eq!(written, Ok(2400));
            let rest: [Frame; BUFFER_FRAMES] = play(audio);
            assert!(rest[..7992].iter().zip(700..).all(|(frame, i)| *frame == [i, -i]));
            assert_eq!(rest[7992], [0, 0]);
            if !is_cut {
                assert!(after > 2, "the write was hardly cut");
                return;
            }
        }
    }

    #[test]
    fn one_program_at_a_time_and_the_output_starts_once() {
        let _guard = with_process();
        let (audio, output) = audio(true);
        let (first, second) = (file("audio"), file("audio"));
        assert_eq!(audio.open(first.clone(), OWRITE).err(), Some("not now"));
        assert!(audio.open(first.clone(), OWRITE).is_ok());
        assert_eq!(audio.open(second.clone(), OWRITE).err(), Some(ERR_INUSE));
        audio.close(&first).unwrap();
        assert!(audio.open(second, OWRITE | OTRUNC).is_ok());
        assert_eq!(output.starts.load(Ordering::Relaxed), 2);
        for mode in [OREAD, ORDWR] {
            assert_eq!(audio.open(file("audio"), mode).err(), Some(ERR_BADARG));
        }
        assert_eq!(audio.open(file("audiostat"), OWRITE).err(), Some(ERR_BADARG));
    }

    #[test]
    fn a_machine_without_an_output_says_so() {
        let _guard = with_process();
        let audio = Box::leak(Box::new(Audio::new()));
        assert_eq!(audio.open(file("audio"), OWRITE).err(), Some(ERR_NOSOUND));
        assert_eq!(audio.write(&file("volume"), 0, b"audio out 5"), Err(ERR_NOSOUND));
        assert_eq!(text(audio, "volume"), "");
    }

    #[test]
    fn the_volume_is_set_for_both_sides_or_one() {
        let _guard = with_process();
        let (audio, _) = audio(false);
        assert_eq!(text(audio, "volume"), "audio out left 100 right 100\nspeed 48000\n");
        for (message, volume) in [
            ("audio out 50\n", "left 50 right 50"),
            ("audio out right 0", "left 50 right 0"),
            ("audio out left 100 right 50", "left 100 right 50"),
        ] {
            assert_eq!(audio.write(&file("volume"), 0, message.as_bytes()), Ok(message.len()));
            assert!(text(audio, "volume").contains(volume), "{message}");
        }
        for message in [
            "",
            "audio",
            "audio out",
            "audio out 101",
            "audio out -1",
            "audio out +1",
            "audio in 5",
            "audio out 5 5",
            "audio out left",
            "audio out left 5 up 5",
            "speed 44100",
        ] {
            assert_eq!(audio.write(&file("volume"), 0, message.as_bytes()), Err(ERR_BADARG));
        }
        let loud = [i16::MIN.to_le_bytes(), i16::MAX.to_le_bytes()].concat();
        audio.write(&file("audio"), 0, &loud).unwrap();
        assert_eq!(play(audio), [[i16::MIN, 8191]]);
    }

    #[test]
    fn the_state_counts_bytes_and_gaps() {
        let _guard = with_process();
        let (audio, _) = audio(false);
        crate::arch::set_test_monotonic_ns(7);
        let sound = file("audio");
        assert!(audio.open(sound.clone(), OWRITE).is_ok());
        play::<4>(audio);
        audio.write(&sound, 0, &frames(0, 6)).unwrap();
        play::<4>(audio);
        assert_eq!(text(audio, "audiostat"), "bufsize 32768 buffered 8 offset 16 time 7\ngaps 0\n");
        play::<4>(audio);
        play::<4>(audio);
        assert!(text(audio, "audiostat").ends_with("buffered 0 offset 24 time 7\ngaps 1\n"));
        // The end of a sound is no gap once the file is closed.
        audio.write(&sound, 0, &frames(0, 6)).unwrap();
        audio.close(&sound).unwrap();
        play::<8>(audio);
        assert!(text(audio, "audiostat").ends_with("gaps 1\n"));
    }

    #[test]
    fn a_program_is_refused_while_another_writes() {
        let _guard = with_process();
        let (audio, _) = audio(false);
        assert!(audio.open(file("audio"), OWRITE).is_ok());
        let second = || audio.open(file("audio"), OWRITE).err();
        assert_eq!(audio.turn.with_interruptible(|()| Ok(second())), Ok(Some(ERR_INUSE)));
    }

    #[test]
    fn the_end_of_one_sound_is_no_gap_of_the_next() {
        let _guard = with_process();
        let (audio, _) = audio(false);
        let sound = file("audio");
        assert!(audio.open(sound.clone(), OWRITE).is_ok());
        audio.write(&sound, 0, &frames(0, 6)).unwrap();
        audio.close(&sound).unwrap();
        assert!(audio.open(sound.clone(), OWRITE).is_ok());
        play::<8>(audio);
        assert!(text(audio, "audiostat").ends_with("gaps 0\n"));
        // An output that is late is one, but only while there is sound.
        audio.count_late();
        assert!(text(audio, "audiostat").ends_with("gaps 0\n"));
        audio.write(&sound, 0, &frames(0, 6)).unwrap();
        audio.count_late();
        assert!(text(audio, "audiostat").ends_with("gaps 1\n"));
    }
}
