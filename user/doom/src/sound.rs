//! The game's sound, on `/dev/audio`.
//!
//! The game has no thread for sound, so each of its frames writes a little ahead of what is
//! being played: up to [`AHEAD_FRAMES`], and never so much that the write would wait.  So does each
//! picture, each wait and each piece of data that is read, as some come without a frame.  What takes
//! longer than that is heard as a gap.  A level starts with a song that is converted first, which
//! may take longer, so before it more is written.

use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use alloc::vec::Vec;
use core::cell::RefCell;
use core::ffi::{c_char, c_float, c_int, c_uint, c_void};

use doomport::sound::{Effect, Frame, Mixer};
use libr9::{Error, File};

/// What is played after now, in frames: 60 ms.
const AHEAD_FRAMES: usize = 2880;

/// The same while a song is converted: 160 ms, which the device has room for.
const SONG_AHEAD_FRAMES: usize = 7680;

const FRAME_LEN: usize = size_of::<Frame>();

/// The game's numbers for sound cards, from the PC's speaker to the last with digital sound.
static DEVICES: [c_int; 9] = [1, 2, 3, 4, 5, 6, 7, 8, 9];

/// The memory of the game that stays until it is released.
const STATIC: c_int = 1;

/// An effect as the game knows it.
#[repr(C)]
pub struct SoundInfo {
    tag: *mut c_char,
    name: [c_char; 9],
    priority: c_int,
    link: *mut SoundInfo,
    pitch: c_int,
    volume: c_int,
    usefulness: c_int,
    lump: c_int,
    channels: c_int,
    data: *mut c_void,
}

/// What the game calls for effects.
#[repr(C)]
pub struct SoundModule {
    devices: *const c_int,
    devices_len: c_int,
    init: extern "C" fn(c_uint) -> c_uint,
    shutdown: extern "C" fn(),
    lump_of: unsafe extern "C" fn(*const SoundInfo) -> c_int,
    update: extern "C" fn(),
    place: extern "C" fn(c_int, c_int, c_int),
    start: unsafe extern "C" fn(*const SoundInfo, c_int, c_int, c_int) -> c_int,
    stop: extern "C" fn(c_int),
    is_playing: extern "C" fn(c_int) -> c_uint,
    cache: Option<extern "C" fn(*mut SoundInfo, c_int)>,
}

// SAFETY: it is never written.
unsafe impl Sync for SoundModule {}

#[unsafe(no_mangle)]
static DG_sound_module: SoundModule = SoundModule {
    devices: DEVICES.as_ptr(),
    devices_len: DEVICES.len() as c_int,
    init,
    shutdown,
    lump_of,
    update,
    place,
    start,
    stop,
    is_playing,
    cache: None,
};

/// Settings of a library that isn't used, which the game keeps in its file.
#[unsafe(no_mangle)]
static mut use_libsamplerate: c_int = 0;
#[unsafe(no_mangle)]
static mut libsamplerate_scale: c_float = 0.65;

unsafe extern "C" {
    fn W_GetNumForName(name: *const c_char) -> c_int;
    fn W_LumpLength(lump: c_uint) -> c_int;
    fn W_CacheLumpNum(lump: c_int, tag: c_int) -> *const u8;
    fn W_ReleaseLumpNum(lump: c_int);
    fn M_TempFile(name: *const c_char) -> *mut c_char;
}

struct Sound {
    audio: File,
    stat: File,
    mixer: Mixer,
    /// The effects that were played, by the number of their lump, and none for what isn't one.
    effects: BTreeMap<c_int, Option<Rc<Effect>>>,
    bytes: Vec<u8>,
}

/// The sound, if the machine has any, of the one thread that a program has.
struct Shared(RefCell<Option<Sound>>);

// SAFETY: a process has one thread.
unsafe impl Sync for Shared {}

static SOUND: Shared = Shared(RefCell::new(None));

/// Do `f` with the sound, if there is some.
fn with<R>(f: impl FnOnce(&mut Sound) -> R) -> Option<R> {
    SOUND.0.borrow_mut().as_mut().map(f)
}

impl Sound {
    fn open() -> Result<Sound, Error> {
        Ok(Sound {
            audio: File::open("/dev/audio", libr9::OWRITE)?,
            stat: File::open("/dev/audiostat", libr9::OREAD)?,
            mixer: Mixer::new(),
            effects: BTreeMap::new(),
            bytes: Vec::new(),
        })
    }

    /// The frames that are written and not played yet.
    fn waiting(&self) -> Result<usize, Error> {
        let mut text = [0; 200];
        let len = libr9::pread(self.stat.fd(), &mut text, 0).ok_or_else(libr9::last_error)?;
        let text = core::str::from_utf8(&text[..len]).unwrap_or("");
        let mut words = text.split_ascii_whitespace().skip_while(|word| *word != "buffered");
        let buffered = words.nth(1).and_then(|word| word.parse::<usize>().ok());
        Ok(buffered.ok_or("audiostat makes no sense")? / FRAME_LEN)
    }

    /// Write what is to be played next, until `ahead` frames wait.
    fn update(&mut self, ahead: usize) -> Result<(), Error> {
        let mut frames = [[0; 2]; 256];
        let mut wanted = ahead.saturating_sub(self.waiting()?);
        self.bytes.clear();
        while wanted > 0 {
            let some = &mut frames[..wanted.min(256)];
            some.fill([0; 2]);
            crate::music::mix(some);
            self.mixer.mix(some);
            self.bytes.extend(some.iter().flatten().flat_map(|sample| sample.to_le_bytes()));
            wanted -= some.len();
        }
        self.audio.write(&self.bytes)
    }
}

/// The effect of the lump, which is read once.  Nothing is borrowed while the game reads it, as it
/// ends the sound and itself if it can't.
fn effect(lump: c_int) -> Option<Rc<Effect>> {
    if let Some(known) = with(|sound| sound.effects.get(&lump).cloned())? {
        return known;
    }
    // SAFETY: the game has a lump of this number and gives its bytes, which stay until they are
    // released.
    let effect = unsafe {
        let len = W_LumpLength(lump as c_uint) as usize;
        let bytes = core::slice::from_raw_parts(W_CacheLumpNum(lump, STATIC), len);
        let effect = Effect::parse(bytes).map(Rc::new);
        W_ReleaseLumpNum(lump);
        effect
    };
    with(|sound| sound.effects.insert(lump, effect.clone()));
    effect
}

/// Take the machine's sound.  Without it the game goes on in silence.
extern "C" fn init(_use_prefix: c_uint) -> c_uint {
    match Sound::open() {
        Ok(sound) => *SOUND.0.borrow_mut() = Some(sound),
        Err(err) => {
            libr9::report("no sound", err);
            return 0;
        }
    }
    1
}

extern "C" fn shutdown() {
    SOUND.0.borrow_mut().take();
}

/// The number of the lump that has an effect: `ds` and its name.
///
/// # Safety
///
/// `info` is one of the game's effects.
unsafe extern "C" fn lump_of(info: *const SoundInfo) -> c_int {
    // SAFETY: the caller's, and its link is null or another.
    let info = unsafe { info.read().link.as_ref().unwrap_or(&*info) };
    let mut name = [0; 2 + 9 + 1];
    name[..2].copy_from_slice(&[b'd' as c_char, b's' as c_char]);
    name[2..11].copy_from_slice(&info.name);
    // SAFETY: the name ends in a zero.
    unsafe { W_GetNumForName(name.as_ptr()) }
}

/// Write what is to be played next, if there is sound.
pub extern "C" fn update() {
    write_ahead(AHEAD_FRAMES);
}

fn write_ahead(ahead: usize) {
    if let Some(Err(err)) = with(|sound| sound.update(ahead)) {
        libr9::report("the sound ends", err);
        shutdown();
    }
}

/// The game has read a piece of its data.
#[unsafe(no_mangle)]
extern "C" fn doom_end_read() {
    update();
}

/// The name of the file for a song that is to be converted now.
///
/// # Safety
///
/// `name` is a C string.
#[unsafe(no_mangle)]
unsafe extern "C" fn doom_song_file(name: *const c_char) -> *mut c_char {
    write_ahead(SONG_AHEAD_FRAMES);
    // SAFETY: the caller's.
    unsafe { M_TempFile(name) }
}

extern "C" fn place(channel: c_int, volume: c_int, place: c_int) {
    with(|sound| sound.mixer.place(channel as usize, volume, place));
}

/// Start an effect, and return its channel, or -1.
///
/// # Safety
///
/// `info` is one of the game's effects.
unsafe extern "C" fn start(
    info: *const SoundInfo,
    channel: c_int,
    volume: c_int,
    place: c_int,
) -> c_int {
    // SAFETY: the caller's.
    let lump = unsafe { (*info).lump };
    let is_started = effect(lump).and_then(|effect| {
        with(|sound| sound.mixer.start(channel as usize, effect, volume, place))
    });
    if is_started == Some(true) { channel } else { -1 }
}

extern "C" fn stop(channel: c_int) {
    with(|sound| sound.mixer.stop(channel as usize));
}

extern "C" fn is_playing(channel: c_int) -> c_uint {
    with(|sound| sound.mixer.is_playing(channel as usize)).unwrap_or(false).into()
}
