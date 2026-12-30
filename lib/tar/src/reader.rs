//! The members of an archive, one after another.

use alloc::string::String;
use alloc::vec::Vec;

use command::{ERR_NOMEM, Error};

use crate::header::{Header, text};
use crate::{BLOCK, Kind, Member, padding};

/// The most bytes of a member that describes the next one.
const EXTRA_MAX: u64 = 1024 * 1024;

const ERR_CUT: &str = "the archive ends in the middle of a member";
const ERR_SUM: &str = "bad checksum in a header";
const ERR_SIZE: &str = "bad size in a header";
const ERR_EXTRA: &str = "bad extended header";

/// Where the bytes of an archive come from.
pub trait Source {
    /// Read some bytes into `buf` and return how many, which is 0 only at the end.
    fn read(&mut self, buf: &mut [u8]) -> Result<usize, Error>;

    /// Pass over `count` bytes without reading them, and return whether that was possible.  Then
    /// the end of the archive must not have come before.
    fn skip(&mut self, count: u64) -> Result<bool, Error>;
}

/// The members of the archive that `S` gives.
pub struct Reader<S> {
    source: S,
    /// Where in the archive the next byte is from.
    position: u64,
    /// The bytes of the member that weren't read yet, and those after them up to a whole block.
    left: u64,
    padding: usize,
    skips_damage: bool,
    has_end: bool,
    was_damaged: bool,
}

/// Why there is no member.
enum Fault {
    /// Something is wrong in a header, and another may follow.
    Damage(&'static str),
    /// The archive can't be read, or has ended.
    Read(Error),
}

/// What an extended header says about the next member.
#[derive(Default)]
struct Extra {
    name: Option<String>,
    size: Option<u64>,
    mtime: Option<u32>,
    user: Option<String>,
    group: Option<String>,
    is_sparse: bool,
}

impl<S: Source> Reader<S> {
    /// The members of `source`.  With `skips_damage` a block that is no header, where one should
    /// be, is passed over.
    pub fn new(source: S, skips_damage: bool) -> Reader<S> {
        Reader {
            source,
            position: 0,
            left: 0,
            padding: 0,
            skips_damage,
            has_end: false,
            was_damaged: false,
        }
    }

    /// Whether the empty block that ends an archive was there.
    pub fn has_end(&self) -> bool {
        self.has_end
    }

    /// Whether blocks were passed over that should have been headers.
    pub fn was_damaged(&self) -> bool {
        self.was_damaged
    }

    /// Where the end of the archive begins, once there are no more members and nothing was
    /// damaged.
    pub fn end(&self) -> u64 {
        self.position - if self.has_end { BLOCK as u64 } else { 0 }
    }

    pub fn into_source(self) -> S {
        self.source
    }

    /// The next member, or `None` at the end of the archive.  What wasn't read of the last one is
    /// passed over.  After damage an empty block can be part of a file, so it ends the archive only
    /// if no member follows.
    pub fn next_member(&mut self) -> Result<Option<Member>, Error> {
        let mut extra = None;
        let mut is_lost = false;
        loop {
            self.pass_over()?;
            let mut block = [0; BLOCK];
            let len = self.fill(&mut block)?;
            let is_empty = len == BLOCK && block == [0; BLOCK];
            if is_empty && is_lost {
                self.has_end = true;
                extra = None;
                continue;
            }
            if len == 0 || is_empty {
                self.has_end |= is_empty;
                return if extra.is_some() { Err(ERR_CUT.into()) } else { Ok(None) };
            }
            if len < BLOCK {
                return Err(ERR_CUT.into());
            }
            match self.header(&block, &mut extra) {
                Ok(None) => {}
                Err(Fault::Damage(_)) if self.skips_damage => {
                    self.was_damaged = true;
                    self.has_end = false;
                    is_lost = true;
                    extra = None;
                }
                Ok(member) => {
                    self.has_end = false;
                    return Ok(member);
                }
                Err(Fault::Damage(why)) => return Err(why.into()),
                Err(Fault::Read(err)) => return Err(err),
            }
        }
    }

    /// The member whose header is in `block`, or `None` when that only adds to `extra`.
    fn header(
        &mut self,
        block: &[u8; BLOCK],
        extra: &mut Option<Extra>,
    ) -> Result<Option<Member>, Fault> {
        let header = Header::new(block).ok_or(Fault::Damage(ERR_SUM))?;
        if let kind @ (b'x' | b'g' | b'L' | b'K') = header.kind() {
            let size = header.size().ok_or(Fault::Damage(ERR_SIZE))?;
            if size > EXTRA_MAX {
                return Err(Fault::Damage(ERR_EXTRA));
            }
            self.expect(size);
            let bytes = self.extra(size).map_err(Fault::Read)?;
            match kind {
                b'g' => {}
                b'x' => extra.get_or_insert_default().parse(&bytes).map_err(Fault::Damage)?,
                b'L' => extra.get_or_insert_default().name = Some(text(&bytes)),
                _ => _ = extra.get_or_insert_default(),
            }
            return Ok(None);
        }
        let extra = extra.take().unwrap_or_default();
        let size = if header.is_alone() { Some(0) } else { extra.size.or(header.size()) };
        let size = size.ok_or(Fault::Damage(ERR_SIZE))?;
        let name = extra.name.filter(|name| !name.is_empty()).unwrap_or_else(|| header.name());
        let mut member = header.member(name, size);
        if extra.is_sparse {
            member.kind = Kind::Other("sparse file");
        }
        member.mtime = extra.mtime.unwrap_or(member.mtime);
        member.user = extra.user.unwrap_or(member.user);
        member.group = extra.group.unwrap_or(member.group);
        self.expect(size);
        Ok(Some(member))
    }

    /// Read some bytes of the member into `buf` and return how many, which is 0 after the last.
    pub fn read(&mut self, buf: &mut [u8]) -> Result<usize, Error> {
        let most = usize::try_from(self.left).unwrap_or(usize::MAX).min(buf.len());
        if most == 0 {
            return Ok(0);
        }
        let len = self.source.read(&mut buf[..most])?;
        if len == 0 {
            return Err(ERR_CUT.into());
        }
        self.left -= len as u64;
        self.position += len as u64;
        Ok(len)
    }

    fn expect(&mut self, size: u64) {
        self.left = size;
        self.padding = padding(size);
    }

    /// Pass over what is left of the member.  Its last block is read, as that tells whether the
    /// archive has all of it.
    fn pass_over(&mut self) -> Result<(), Error> {
        let mut block = [0; BLOCK];
        let far = self.left.saturating_sub(1) / BLOCK as u64 * BLOCK as u64;
        if far > 0 && self.source.skip(far)? {
            self.left -= far;
            self.position += far;
        }
        while self.read(&mut block)? > 0 {}
        let count = core::mem::take(&mut self.padding);
        if self.fill(&mut block[..count])? < count {
            return Err(ERR_CUT.into());
        }
        Ok(())
    }

    /// Fill `buf` as far as the archive goes, and return how far that is.
    fn fill(&mut self, buf: &mut [u8]) -> Result<usize, Error> {
        let mut len = 0;
        while len < buf.len() {
            match self.source.read(&mut buf[len..])? {
                0 => break,
                count => len += count,
            }
        }
        self.position += len as u64;
        Ok(len)
    }

    /// The bytes of a member that describes the next one, which are at most [`EXTRA_MAX`].
    fn extra(&mut self, size: u64) -> Result<Vec<u8>, Error> {
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(size as usize).map_err(|_| ERR_NOMEM)?;
        let mut block = [0; BLOCK];
        loop {
            match self.read(&mut block)? {
                0 => return Ok(bytes),
                len => bytes.extend_from_slice(&block[..len]),
            }
        }
    }
}

impl Extra {
    /// Take what is known of the lines `length key=value` in `bytes`.
    fn parse(&mut self, mut bytes: &[u8]) -> Result<(), &'static str> {
        while !bytes.is_empty() {
            let (line, rest) = split_line(bytes).ok_or(ERR_EXTRA)?;
            bytes = rest;
            let at = line.iter().position(|&byte| byte == b'=').ok_or(ERR_EXTRA)?;
            let value = String::from_utf8_lossy(&line[at + 1..]);
            match &line[..at] {
                b"path" => self.name = Some(value.into_owned()),
                b"size" => {
                    let size = value.parse().ok().filter(|&size| i64::try_from(size).is_ok());
                    self.size = Some(size.ok_or(ERR_SIZE)?);
                }
                b"mtime" => {
                    let seconds = value.split_once('.').map_or(&*value, |(seconds, _)| seconds);
                    let seconds = seconds.parse::<i64>().ok();
                    self.mtime = seconds.map(|time| time.clamp(0, u32::MAX.into()) as u32);
                }
                b"uname" => self.user = Some(value.into_owned()),
                b"gname" => self.group = Some(value.into_owned()),
                key if key.starts_with(b"GNU.sparse.") => self.is_sparse = true,
                _ => {}
            }
        }
        Ok(())
    }
}

/// The first line of `bytes`, without its length and the newline, and what comes after it.
fn split_line(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let blank = bytes.iter().position(|&byte| byte == b' ')?;
    let len: usize = str::from_utf8(&bytes[..blank]).ok()?.parse().ok()?;
    let (line, rest) = bytes.split_at_checked(len)?;
    let line = line.get(blank + 1..)?.strip_suffix(b"\n")?;
    Some((line, rest))
}
