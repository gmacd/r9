//! The PCI device `#$`: 9front's, for reading what a machine has on PCI.  Its
//! directory `pci` has two files for each function, named by the function's bus,
//! device and function numbers:
//!
//! - `1.0.0ctl` reads as one line: the class code, the vendor and device ID, the
//!   interrupt line, and for each BAR its number, address and size.
//! - `1.0.0raw` is the function's config space, little-endian.
//!
//! Nothing can be written.  9front's `raw` can, but a stray write there can move
//! the device that the console is in.
//!
//! A machine gives the device its functions with [`register`].  With none, `pci`
//! is empty.

use core::fmt::Write;

use alloc::sync::Arc;

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, Owner, Text};
use crate::once::Once;
use crate::pci::{CONFIG_LEN, NUM_BARS};
use crate::syscall::OREAD;

/// Where a BAR is, and its size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bar {
    pub address: u64,
    pub size: u64,
}

/// A PCI function, by its numbers, and its BARs.  Asking a BAR for its size
/// turns the function off, so whoever placed them says what they are.
#[derive(Clone, Copy, Debug)]
pub struct Function {
    pub bus: u8,
    pub device: u8,
    pub function: u8,
    pub bars: [Option<Bar>; NUM_BARS],
}

/// A machine's PCI functions.
pub trait Bus: Sync {
    fn functions(&self) -> &[Function];

    /// Read the 32-bit config register at `reg` of the function at index `n`.
    fn read32(&self, n: usize, reg: usize) -> crate::Result<u32>;
}

/// The PCI device.
pub struct Pci;

static BUS: Once<&'static dyn Bus> = Once::new();

/// Serve the functions of `bus`.  Only the first call does anything.
pub fn register(bus: &'static dyn Bus) {
    let _ = BUS.set(bus);
}

/// The most bytes a `ctl` line takes: the IDs, and a number, an address and a
/// size for each BAR.
const LINE_MAX: usize = "06.04.00 1de4/0001 255\n".len() + NUM_BARS * (3 + 16 + 1 + 20);

/// The most bytes the name of a file takes.
const FILE_NAME_MAX: usize = "255.255.255ctl".len();

const REVISION_CLASS: usize = 0x08;
const INTERRUPT: usize = 0x3c;

/// What the device serves, by qid path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum File {
    Root,
    Directory,
    /// The `ctl` file of the function at this index.
    Ctl(usize),
    /// Its `raw` file.
    Raw(usize),
}

impl File {
    fn qid(self) -> Qid {
        let (path, ty) = match self {
            File::Root => (0, QTDIR),
            File::Directory => (1, QTDIR),
            File::Ctl(n) => (2 + 2 * n as u64, 0),
            File::Raw(n) => (3 + 2 * n as u64, 0),
        };
        Qid { path, version: 0, ty }
    }

    fn of(chan: &Chan) -> File {
        match chan.qid().path {
            0 => File::Root,
            1 => File::Directory,
            path if path % 2 == 0 => File::Ctl((path as usize - 2) / 2),
            path => File::Raw((path as usize - 3) / 2),
        }
    }

    fn len(self) -> u64 {
        if let File::Raw(_) = self { CONFIG_LEN as u64 } else { 0 }
    }
}

/// The name of the file `kind` of a function.
fn name(function: &Function, kind: &str) -> Text<FILE_NAME_MAX> {
    let Function { bus, device, function, .. } = function;
    Text::format(format_args!("{bus}.{device}.{function}{kind}"))
}

fn functions(bus: Option<&dyn Bus>) -> &[Function] {
    bus.map_or(&[], |bus| bus.functions())
}

/// The files of the directory `pci`.
fn files(bus: Option<&dyn Bus>) -> impl Iterator<Item = (File, Text<FILE_NAME_MAX>)> {
    functions(bus).iter().enumerate().flat_map(|(n, function)| {
        [(File::Ctl(n), name(function, "ctl")), (File::Raw(n), name(function, "raw"))]
    })
}

/// The line that `ctl` of the function at index `n` reads as.
fn ctl(bus: &dyn Bus, n: usize) -> crate::Result<Text<LINE_MAX>> {
    let function = bus.functions().get(n).ok_or(ERR_NOENT)?;
    let [_, program, subclass, class] = bus.read32(n, REVISION_CLASS)?.to_le_bytes();
    let id = bus.read32(n, 0)?;
    let line = bus.read32(n, INTERRUPT)? as u8;
    let mut text = Text::format(format_args!(
        "{class:02x}.{subclass:02x}.{program:02x} {:04x}/{:04x} {line:3}",
        id as u16,
        id >> 16,
    ));
    for (bar, place) in function.bars.iter().enumerate() {
        if let Some(Bar { address, size }) = place {
            let _ = write!(text, " {bar}:{address:08x} {size}");
        }
    }
    let _ = writeln!(text);
    Ok(text)
}

/// Read the config space of the function at index `n` from `offset`, which ends
/// at [`CONFIG_LEN`].  Every access is of a whole aligned register.
fn raw(bus: &dyn Bus, n: usize, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let start = usize::try_from(offset).unwrap_or(CONFIG_LEN).min(CONFIG_LEN);
    let len = buf.len().min(CONFIG_LEN - start);
    let mut done = 0;
    while done < len {
        let at = start + done;
        let word = bus.read32(n, at & !3)?.to_le_bytes();
        let bytes = &word[at % 4..];
        let count = bytes.len().min(len - done);
        buf[done..done + count].copy_from_slice(&bytes[..count]);
        done += count;
    }
    Ok(len)
}

/// Read `file`, which is not the root, of `bus`.
fn read(bus: Option<&dyn Bus>, file: File, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    match (file, bus) {
        (File::Ctl(n), Some(bus)) => Ok(ctl(bus, n)?.read_at(offset, buf)),
        (File::Raw(n), Some(bus)) => raw(bus, n, offset, buf),
        (File::Directory, _) => {
            let children = files(bus).map(|(file, name)| (file.qid(), name, file.len()));
            dev::read_records_with_len(dev::PCI, offset, buf, children)
        }
        _ => Err(ERR_NOENT),
    }
}

fn bus() -> Option<&'static dyn Bus> {
    BUS.get().copied()
}

/// The qid of the device's root.
pub fn root_qid() -> Qid {
    File::Root.qid()
}

impl Dev for Pci {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(ERR_BADSPEC) }
    }

    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        let found = match File::of(dir) {
            File::Root if elem == b"pci" => Some(File::Directory),
            File::Directory => {
                files(bus()).find(|(_, name)| name.as_bytes() == elem).map(|(file, _)| file)
            }
            _ => None,
        };
        found.map(|file| file.qid().into()).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let file = File::of(chan);
        let found = files(bus()).find(|(known, _)| *known == file);
        let name = match (file, &found) {
            (File::Root, _) => core::str::from_utf8(crate::devroot::last_component(chan.name()))
                .map_err(|_| ERR_NOENT)?,
            (File::Directory, _) => "pci",
            (_, Some((_, name))) => name.as_ref(),
            (_, None) => return Err(ERR_NOENT),
        };
        dev::record_with_len(dev::PCI, chan.qid(), name, file.len()).encode(buf)
    }

    fn length(&self, chan: &Chan) -> crate::Result<u64> {
        match File::of(chan) {
            file @ File::Raw(_) => Ok(file.len()),
            _ => Err(dev::ERR_UNSUPPORTED),
        }
    }

    fn owner(&self, _qid: Qid) -> Owner {
        Owner::Host
    }

    /// Nothing here is written.
    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        Ok(if qid.is_dir() { 0o555 } else { 0o444 })
    }

    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if mode == OREAD { Ok(chan) } else { Err(ERR_BADARG) }
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        match File::of(chan) {
            File::Root => {
                let children = [(File::Directory.qid(), "pci")];
                dev::read_records(dev::PCI, offset, buf, &children)
            }
            file => read(bus(), file, offset, buf),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A bridge, and below it a device whose config registers hold their own
    /// offsets, but for its IDs.
    struct Fake([Function; 2]);

    impl Bus for Fake {
        fn functions(&self) -> &[Function] {
            &self.0
        }

        fn read32(&self, n: usize, reg: usize) -> crate::Result<u32> {
            crate::pci::check_register(reg)?;
            match (n, reg) {
                (0, _) => Err("the link is down"),
                (_, 0x00) => Ok(0x0001_1de4),
                (_, 0x08) => Ok(0x0200_1301),
                (_, 0x3c) => Ok(0x0000_01ff),
                _ => Ok(reg as u32),
            }
        }
    }

    fn fake() -> Fake {
        let mut bars = [None; NUM_BARS];
        bars[0] = Some(Bar { address: 0x41_0000, size: 0x4000 });
        bars[2] = Some(Bar { address: 0x10_0000_0000, size: 0x1_0000 });
        let bridge = Function { bus: 0, device: 0, function: 0, bars: [None; NUM_BARS] };
        Fake([bridge, Function { bus: 1, bars, ..bridge }])
    }

    #[test]
    fn a_function_has_two_files() {
        let bus = fake();
        let names: Vec<_> =
            files(Some(&bus)).map(|(_, name)| String::from(name.as_ref())).collect();
        assert_eq!(names, ["0.0.0ctl", "0.0.0raw", "1.0.0ctl", "1.0.0raw"]);
        assert_eq!(files(None).count(), 0);
        let last = Function { bus: 255, device: 255, function: 255, bars: [None; NUM_BARS] };
        assert_eq!(name(&last, "raw").as_ref(), "255.255.255raw");
    }

    #[test]
    fn a_qid_names_its_file() {
        for file in [File::Root, File::Directory, File::Ctl(0), File::Raw(0), File::Raw(7)] {
            let chan = Chan::new(dev::PCI, file.qid(), b"/dev/x").unwrap();
            assert_eq!(File::of(&chan), file);
        }
    }

    #[test]
    fn ctl_gives_the_ids_and_bars() {
        let line = ctl(&fake(), 1).unwrap();
        assert_eq!(line.as_ref(), "02.00.13 1de4/0001 255 0:00410000 16384 2:1000000000 65536\n");
        assert_eq!(ctl(&fake(), 0).err(), Some("the link is down"));
        assert_eq!(ctl(&fake(), 2).err(), Some(ERR_NOENT));
    }

    #[test]
    fn the_longest_line_fits() {
        let mut bus = fake();
        bus.0[1].bars = [Some(Bar { address: u64::MAX, size: u64::MAX }); NUM_BARS];
        assert_eq!(ctl(&bus, 1).unwrap().as_bytes().len(), LINE_MAX);
    }

    #[test]
    fn raw_reads_any_bytes_of_config_space() {
        let bus = fake();
        let read = |offset, len| {
            let mut buf = vec![0xaa; len];
            raw(&bus, 1, offset, &mut buf).map(|n| buf[..n].to_vec())
        };
        assert_eq!(read(0, 4), Ok(vec![0xe4, 0x1d, 1, 0]));
        assert_eq!(read(2, 2), Ok(vec![1, 0]));
        assert_eq!(read(0x105, 1), Ok(vec![1]));
        assert_eq!(read(0x102, 5), Ok(vec![0, 0, 4, 1, 0]));
        assert_eq!(read(0xffe, 8), Ok(vec![0, 0]));
        assert_eq!(read(0x1000, 4), Ok(vec![]));
        assert_eq!(read(u64::MAX, 4), Ok(vec![]));
        assert_eq!(read(0, 0x2000).unwrap().len(), 0x1000);
    }

    #[test]
    fn a_machine_without_pci_has_an_empty_directory() {
        assert_eq!(read(None, File::Directory, 0, &mut [0; 256]), Ok(0));
        assert_eq!(read(None, File::Ctl(0), 0, &mut [0; 256]), Err(ERR_NOENT));
    }

    #[test]
    fn nothing_opens_for_writing() {
        for file in [File::Directory, File::Raw(0)] {
            let chan = Chan::new(dev::PCI, file.qid(), b"/dev/x").unwrap();
            assert!(Pci.open(Arc::clone(&chan), OREAD).is_ok());
            assert!(Pci.open(chan, crate::syscall::ORDWR).is_err());
        }
    }
}
