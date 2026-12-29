//! The files that the editor reads and writes, and the screen.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use acme::{Editor, Files, Give, Rect, Surface};
use libr9::screen::Pixels;
use libr9::{Dir, ERR_NOMEM, Error, File, OwnedStat, Stat};

use crate::processes::end_alarm;

/// The most bytes that a text is read of, as some files have no end.
const LARGEST: usize = 256 << 20;

/// The milliseconds to wait for the next bytes of a file: a server may never send any.
const PATIENCE: u64 = 5000;

const BLOCK: usize = 8192;

/// The files, and the screen for what is to be seen before they are read or written.
pub struct Disk {
    pixels: Pixels,
}

impl Disk {
    pub fn new(pixels: Pixels) -> Disk {
        Disk { pixels }
    }

    /// Draw what has changed, if anything has, and show it.
    pub fn draw(&mut self, editor: &mut Editor) -> Result<(), Error> {
        let damage = editor.draw(&mut Picture(&mut self.pixels));
        let all = damage.areas().iter().copied().reduce(|all, area| all.around(&area));
        let Some(all) = all else { return Ok(()) };
        let Rect { left, top, .. } = all;
        self.pixels.flip_part([left as usize, top as usize], [all.width(), all.height()])
    }
}

struct Picture<'a>(&'a mut Pixels);

impl Surface for Picture<'_> {
    fn row(&mut self, y: usize) -> &mut [u32] {
        if y < self.0.screen().height { self.0.row(y) } else { &mut [] }
    }
}

impl Files for Disk {
    /// A picture that fails is told of when the next one does.
    fn show(&mut self, editor: &mut Editor) {
        let _ = self.draw(editor);
    }

    /// The window system moves it only in the current window, and while it is in there.
    fn point(&mut self, x: i32, y: i32) {
        let mouse = File::open("/dev/mouse", libr9::OWRITE);
        let _ = mouse.and_then(|mouse| mouse.write(format!("m {x} {y}").as_bytes()));
    }

    /// It has the number of this process at its end.
    fn beside(&mut self, path: &str) -> String {
        format!("{path}.~{}", libr9::own_pid().unwrap_or_default())
    }

    fn now(&mut self) -> u64 {
        libr9::nsec().unsigned_abs() / 1_000_000
    }

    /// A file whose replacement was cut short is there again first.
    fn stat(&mut self, path: &str) -> Result<OwnedStat, Error> {
        libr9::path_stat(path).or_else(|err| {
            if err.is_not_found() {
                libr9::finish_replace(path)?;
            }
            libr9::path_stat(path)
        })
    }

    fn read(&mut self, path: &str) -> Result<Vec<u8>, Error> {
        let file = File::open(path, libr9::OREAD)?;
        let mut bytes = Vec::new();
        let mut block = [0; BLOCK];
        loop {
            libr9::alarm(PATIENCE);
            let read = file.read(&mut block);
            end_alarm();
            let len = match read {
                Err(err) if err.is_interrupted() => return Err("nothing came to read".into()),
                read => read?,
            };
            if len == 0 {
                return Ok(bytes);
            }
            if bytes.len() + len > LARGEST {
                return Err("file too large".into());
            }
            bytes.try_reserve(len).map_err(|_| ERR_NOMEM)?;
            bytes.extend_from_slice(&block[..len]);
        }
    }

    fn list(
        &mut self,
        path: &str,
        each: &mut dyn FnMut(&str, bool) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let mut dir = Dir::open(path)?;
        while let Some(entry) = dir.next_entry()? {
            each(entry.name, entry.qid.is_dir())?;
        }
        Ok(())
    }

    fn check_writable(&mut self, path: &str) -> Result<(), Error> {
        File::open(path, libr9::OWRITE).map(drop)
    }

    fn write(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Error> {
        let file = File::create(path, libr9::OWRITE, mode)?;
        pieces.into_iter().try_for_each(|piece| file.write(piece))?;
        file.close()
    }

    fn write_by(&mut self, path: &str, mode: u32, give: &mut Give) -> Result<(), Error> {
        let file = File::create(path, libr9::OWRITE, mode)?;
        give(&mut |piece| file.write(piece))?;
        file.close()
    }

    fn set_mode(&mut self, path: &str, mode: u32) -> Result<(), Error> {
        libr9::path_wstat(path, &Stat { mode, ..Stat::unchanged() })
    }

    fn replace(&mut self, path: &str, new: &str) -> Result<(), Error> {
        libr9::path_replace(path, new)
    }

    fn remove(&mut self, path: &str) -> Result<(), Error> {
        libr9::path_remove(path)
    }
}
