//! The file `snarf`, which holds the text that was cut or copied, one for all windows, and `text`,
//! which gives all the text of its window.
//!
//! Both are read as they were when they were opened, however long that takes, so nobody reads
//! half of one text and half of another.  What is written to `snarf` replaces what it held once the
//! file is closed, all of it at the same time.

use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use alloc::vec::Vec;

use wintext::KEPT;

/// The most bytes that `snarf` holds, which is room for all the text of a window.
pub(crate) const SNARF_MAX: usize = 2 * KEPT;

/// The most openings of `snarf` and `text` at once, in all windows together, as each may hold as
/// much as that.
pub(crate) const OPEN_MAX: usize = 16;

const ERR_OPENINGS: &str = "too many programs have snarf or text open";
const ERR_FULL: &str = "too much text for snarf";
const ERR_OFFSET: &str = "bad offset in snarf";

/// What an opening of a file is for.
struct Opening {
    /// What is read.
    text: Rc<[u8]>,
    /// What is to be in `snarf`, once something was written, or the file was emptied.
    new: Option<Vec<u8>>,
}

#[derive(Default)]
pub(crate) struct Copies {
    snarf: Rc<[u8]>,
    /// The openings, by their fids.
    openings: BTreeMap<u32, Opening>,
}

impl Copies {
    /// What was cut or copied last.
    pub fn snarf(&self) -> Rc<[u8]> {
        self.snarf.clone()
    }

    /// Have `snarf` hold `text`, unless that is empty.
    pub fn set_snarf(&mut self, text: Vec<u8>) {
        if !text.is_empty() {
            self.snarf = text.into();
        }
    }

    /// It is an error if there are too many openings for one more.
    pub fn check_room(&self) -> Result<(), &'static str> {
        if self.openings.len() < OPEN_MAX { Ok(()) } else { Err(ERR_OPENINGS) }
    }

    /// `fid` is an opening of a file that holds `text`, and is empty when that is `snarf` and
    /// `is_emptied`.
    pub fn open(&mut self, fid: u32, text: Rc<[u8]>, is_emptied: bool) {
        self.openings.insert(fid, Opening { text, new: is_emptied.then(Vec::new) });
    }

    /// Up to `count` bytes from `offset` on of what `fid` gives.
    pub fn read(&self, fid: u32, offset: u64, count: usize) -> &[u8] {
        let text = self.openings.get(&fid).map_or(&[][..], |opening| &opening.text);
        let start = usize::try_from(offset).unwrap_or(usize::MAX).min(text.len());
        &text[start..text.len().min(start.saturating_add(count))]
    }

    /// Write `data` at `offset` of `snarf`, open as `fid`.  The first write takes away what is there
    /// from `offset` on.  One that there is no room for changes nothing.
    pub fn write(&mut self, fid: u32, offset: u64, data: &[u8]) -> Result<(), &'static str> {
        let Some(Opening { text, new }) = self.openings.get_mut(&fid) else { return Ok(()) };
        let len = new.as_ref().map_or(text.len(), Vec::len);
        let offset = usize::try_from(offset).ok().filter(|&offset| offset <= len);
        let offset = offset.ok_or(ERR_OFFSET)?;
        let end = offset.saturating_add(data.len());
        if end > SNARF_MAX {
            return Err(ERR_FULL);
        }
        let new = new.get_or_insert_with(|| text[..offset].to_vec());
        new.resize(len.min(new.len()).max(end), 0);
        new[offset..end].copy_from_slice(data);
        Ok(())
    }

    /// `fid` is closed.
    pub fn close(&mut self, fid: u32) {
        if let Some(new) = self.openings.remove(&fid).and_then(|opening| opening.new) {
            self.snarf = new.into();
        }
    }
}
