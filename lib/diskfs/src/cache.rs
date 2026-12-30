//! Blocks of a device that are kept in memory, so that they are read once.

use crate::{Block, Device};

/// The most blocks that a [`Cache`] keeps.
pub const CACHE_MAX: usize = 256;

/// The number of a place that has no block.  No device has as many.
const NONE: u32 = u32::MAX;

/// What is in a place of the memory.
#[derive(Clone, Copy)]
struct Tag {
    block: u32,
    /// The count of the requests when it was last read or written.
    used: u32,
}

/// The device `D` with memory for some of its blocks, of which the one that was used the longest
/// time ago goes for another.
///
/// Each write goes to the device at once, and is kept here only when it has succeeded.  So the
/// device has the same writes in the same order as without this, and a block that couldn't be
/// written is read from it again.  Nothing else may write to the device: that would not be seen.
///
/// A smaller memory, or none, costs time and nothing else.
pub struct Cache<D, M> {
    pub(crate) dev: D,
    blocks: M,
    tags: [Tag; CACHE_MAX],
    count: u32,
}

impl<D: Device, M: AsMut<[Block]>> Cache<D, M> {
    /// Keep blocks of `dev` in `blocks`, of which [`CACHE_MAX`] are used at most.
    pub fn new(dev: D, blocks: M) -> Cache<D, M> {
        Cache { dev, blocks, tags: [Tag { block: NONE, used: 0 }; CACHE_MAX], count: 0 }
    }

    /// Use the memory `blocks` from now on.  What was kept is read again.
    pub fn set_memory(&mut self, blocks: M) {
        self.blocks = blocks;
        self.forget();
    }

    /// The device, to which nothing may be written past this.
    pub fn device(&self) -> &D {
        &self.dev
    }

    fn forget(&mut self) {
        self.tags.iter_mut().for_each(|tag| tag.block = NONE);
    }

    /// The place that has `block`, or else the one to put it in, if there is any memory.
    fn place(&mut self, block: u32) -> Option<usize> {
        self.count = self.count.wrapping_add(1);
        let mut found = None;
        let mut oldest = 0;
        for (index, tag) in self.tags.iter().take(self.blocks.as_mut().len()).enumerate() {
            if tag.block == block {
                return Some(index);
            }
            let age = if tag.block == NONE { NONE } else { self.count.wrapping_sub(tag.used) };
            if found.is_none() || age > oldest {
                (found, oldest) = (Some(index), age);
            }
        }
        found
    }

    /// Note that the place `index` has `block` now.
    fn note(&mut self, index: usize, block: u32) {
        self.tags[index] = Tag { block, used: self.count };
    }
}

impl<D: Device, M: AsMut<[Block]>> Device for Cache<D, M> {
    fn count(&self) -> u32 {
        self.dev.count()
    }

    fn read(&mut self, block: u32, data: &mut Block) -> Result<(), &'static str> {
        let Some(index) = self.place(block) else { return self.dev.read(block, data) };
        let kept = &mut self.blocks.as_mut()[index];
        if self.tags[index].block != block {
            self.tags[index].block = NONE;
            self.dev.read(block, kept)?;
        }
        data.copy_from_slice(&kept[..]);
        self.note(index, block);
        Ok(())
    }

    fn write(&mut self, block: u32, data: &Block) -> Result<(), &'static str> {
        let Some(index) = self.place(block) else { return self.dev.write(block, data) };
        self.tags[index].block = NONE;
        self.dev.write(block, data)?;
        self.blocks.as_mut()[index].copy_from_slice(data);
        self.note(index, block);
        Ok(())
    }

    fn flush(&mut self) -> Result<(), &'static str> {
        self.dev.flush().inspect_err(|_| self.forget())
    }
}
