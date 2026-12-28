//! The blocks of files: the bitmap they are taken from, and the pointers that lead
//! to them.

use crate::fs::Fs;
use crate::layout::*;
use crate::{BLOCK, Block, Device, ERR_DAMAGED, ERR_FULL};

/// The one block of the bitmap that is in memory, and whether the disk has another
/// version of it.
pub(crate) struct Bitmap {
    at: u32,
    bits: Block,
    is_changed: bool,
}

impl Bitmap {
    pub(crate) const EMPTY: Bitmap = Bitmap { at: 0, bits: [0; BLOCK], is_changed: false };
}

/// The pointers that lead to one block of a file and to those next to it.  They are
/// those of an inode to data, or those of a block, which an inode or a block of
/// pointers to such blocks leads to.
struct Path {
    /// The first block of the file that `table` is for.
    base: u32,
    /// How many blocks it is for.
    len: u32,
    table: Block,
    /// The block `table` is in: 0 when it has none yet, `None` when it is the inode.
    table_at: Option<u32>,
    outer: Block,
    /// The block `outer` is in, likewise, and `None` too when the inode leads to
    /// `table`.
    outer_at: Option<u32>,
}

impl Path {
    /// Which pointer of `outer` leads to `table`.
    fn outer_index(&self) -> u32 {
        (self.base - DIRECT as u32) / FANOUT - 1
    }
}

impl<D: Device> Fs<D> {
    /// Read the block `block`, which must be one that a file can have.
    fn read_data(&mut self, block: u32, data: &mut Block) -> Result<(), &'static str> {
        if !self.layout.is_data(block) {
            return Err(ERR_DAMAGED);
        }
        self.dev.read(block, data)
    }

    /// Write the block `block`, which must be one that a file can have.
    fn write_data(&mut self, block: u32, data: &Block) -> Result<(), &'static str> {
        if !self.layout.is_data(block) {
            return Err(ERR_DAMAGED);
        }
        self.write_block(block, data)
    }

    /// Have the part of the bitmap in memory that `block` is in.
    fn load_bitmap(&mut self, block: u32) -> Result<(), &'static str> {
        let at = BITMAP + block / BITS;
        if self.bitmap.at != at {
            self.save_bitmap()?;
            self.bitmap.at = 0;
            self.dev.read(at, &mut self.bitmap.bits)?;
            self.bitmap.at = at;
        }
        Ok(())
    }

    /// Write what has changed of the bitmap.
    fn save_bitmap(&mut self) -> Result<(), &'static str> {
        if self.bitmap.is_changed {
            let bits = self.bitmap.bits;
            self.write_block(self.bitmap.at, &bits)?;
            self.bitmap.is_changed = false;
        }
        Ok(())
    }

    fn is_marked(&mut self, block: u32) -> Result<bool, &'static str> {
        self.load_bitmap(block)?;
        let bit = block % BITS;
        Ok(self.bitmap.bits[bit as usize / 8] & 1 << (bit % 8) != 0)
    }

    fn flip(&mut self, block: u32) {
        let bit = block % BITS;
        self.bitmap.bits[bit as usize / 8] ^= 1 << (bit % 8);
        self.bitmap.is_changed = true;
    }

    /// Count the blocks that no file has.
    pub(crate) fn count_free(&mut self) -> Result<u32, &'static str> {
        let mut free = 0;
        for block in self.layout.data..self.layout.copy() {
            free += !self.is_marked(block)? as u32;
        }
        Ok(free)
    }

    /// Mark a free block as used, and give it.
    fn take_block(&mut self) -> Result<u32, &'static str> {
        for _ in self.layout.data..self.layout.copy() {
            let block = self.next_block;
            self.next_block =
                if self.layout.is_data(block + 1) { block + 1 } else { self.layout.data };
            if !self.is_marked(block)? {
                self.flip(block);
                self.free -= 1;
                return Ok(block);
            }
        }
        Err(ERR_FULL)
    }

    /// Mark `block` as free.
    fn give_block(&mut self, block: u32) -> Result<(), &'static str> {
        if !self.layout.is_data(block) || !self.is_marked(block)? {
            return Err(ERR_DAMAGED);
        }
        self.flip(block);
        self.free += 1;
        Ok(())
    }

    /// The pointers of the file `inode` that lead to its block `index`.
    fn path(&mut self, inode: &Inode, index: u32) -> Result<Path, &'static str> {
        let mut path = Path {
            base: 0,
            len: DIRECT as u32,
            table: [0; BLOCK],
            table_at: None,
            outer: [0; BLOCK],
            outer_at: None,
        };
        let Some(beyond) = index.checked_sub(DIRECT as u32) else {
            for (index, &block) in (0..).zip(&inode.pointers[..DIRECT]) {
                set_pointer(&mut path.table, index, block);
            }
            return Ok(path);
        };
        path.base = index - beyond % FANOUT;
        path.len = FANOUT;
        let mut table_at = inode.pointers[DIRECT];
        if beyond >= FANOUT {
            let outer_at = inode.pointers[DIRECT + 1];
            if outer_at != 0 {
                self.read_data(outer_at, &mut path.outer)?;
            }
            path.outer_at = Some(outer_at);
            table_at = pointer(&path.outer, path.outer_index());
        }
        if table_at != 0 {
            self.read_data(table_at, &mut path.table)?;
        }
        path.table_at = Some(table_at);
        Ok(path)
    }

    /// Write the pointers `path` to where they are, all but those of the inode, which
    /// `inode` is given.
    fn save_path(&mut self, inode: &mut Inode, path: &mut Path) -> Result<(), &'static str> {
        let Some(table_at) = path.table_at else {
            for (index, block) in (0..).zip(&mut inode.pointers[..DIRECT]) {
                *block = pointer(&path.table, index);
            }
            return Ok(());
        };
        self.write_data(table_at, &path.table)?;
        let Some(outer_at) = path.outer_at else {
            inode.pointers[DIRECT] = table_at;
            return Ok(());
        };
        let index = path.outer_index();
        if pointer(&path.outer, index) != table_at {
            set_pointer(&mut path.outer, index, table_at);
            self.write_data(outer_at, &path.outer)?;
        }
        inode.pointers[DIRECT + 1] = outer_at;
        Ok(())
    }

    /// The disk's block for the block `index` of the file `inode`, or 0 when it has
    /// none.
    fn lookup(&mut self, inode: &Inode, index: u32) -> Result<u32, &'static str> {
        if let Some(&block) = inode.pointers[..DIRECT].get(index as usize) {
            return Ok(block);
        }
        let path = self.path(inode, index)?;
        Ok(pointer(&path.table, index - path.base))
    }

    /// Copy the block `index` of the file `inode` to `data`.
    pub(crate) fn read_file_block(
        &mut self,
        inode: &Inode,
        index: u32,
        data: &mut Block,
    ) -> Result<(), &'static str> {
        match self.lookup(inode, index)? {
            0 => data.fill(0),
            block => self.read_data(block, data)?,
        }
        Ok(())
    }

    /// Fail unless there is room for what the file `inode` lacks of its blocks `first`
    /// through `last`.
    pub(crate) fn check_room(
        &mut self,
        inode: &Inode,
        first: u32,
        last: u32,
    ) -> Result<(), &'static str> {
        let mut need = 0;
        let mut has_outer = false;
        let mut next = first;
        while next <= last {
            let path = self.path(inode, next)?;
            let stop = (last + 1).min(path.base + path.len);
            let lacks = |index: &u32| pointer(&path.table, index - path.base) == 0;
            need += (next..stop).filter(lacks).count();
            need += (path.table_at == Some(0)) as usize;
            need += (path.outer_at == Some(0) && !has_outer) as usize;
            has_outer = path.outer_at.is_some();
            next = stop;
        }
        if need > self.free as usize { Err(ERR_FULL) } else { Ok(()) }
    }

    /// Zero what the last block of the file `inode` has after its end.
    fn clear_tail(&mut self, inode: &Inode) -> Result<(), &'static str> {
        let used = (inode.length % BLOCK as u64) as usize;
        if used == 0 {
            return Ok(());
        }
        let block = self.lookup(inode, blocks_in(inode.length) - 1)?;
        if block == 0 {
            return Ok(());
        }
        let mut data = [0; BLOCK];
        self.read_data(block, &mut data)?;
        let zeros = &[0; BLOCK][used..];
        if data[used..] != *zeros {
            data[used..].copy_from_slice(zeros);
            self.write_data(block, &data)?;
        }
        Ok(())
    }

    /// Write `data`, which is not empty and ends in a block a file can have, at
    /// `offset` of the file `inode`.  All is on the disk then but the inode.
    pub(crate) fn store(
        &mut self,
        inode: &mut Inode,
        offset: u64,
        data: &[u8],
    ) -> Result<(), &'static str> {
        let end = offset + data.len() as u64;
        let first = (offset / BLOCK as u64) as u32;
        let stop = blocks_in(end);
        self.check_room(inode, first, stop - 1)?;
        let had = blocks_in(inode.length);
        if first >= had {
            self.clear_tail(inode)?;
        }
        let mut rest = data;
        let mut start = (offset % BLOCK as u64) as usize;
        let mut next = first;
        while next < stop {
            let mut path = self.path(inode, next)?;
            let part = next..stop.min(path.base + path.len);
            let mut is_new = [false; FANOUT as usize];
            let mut has_new = false;
            for index in part.clone() {
                let index = index - path.base;
                if pointer(&path.table, index) == 0 {
                    set_pointer(&mut path.table, index, self.take_block()?);
                    is_new[index as usize] = true;
                    has_new = true;
                }
            }
            for at in [&mut path.table_at, &mut path.outer_at] {
                if *at == Some(0) {
                    *at = Some(self.take_block()?);
                }
            }
            self.save_bitmap()?;
            for index in part.clone() {
                let block = pointer(&path.table, index - path.base);
                let len = rest.len().min(BLOCK - start);
                let (now, later) = rest.split_at(len);
                let mut whole = [0; BLOCK];
                if len < BLOCK && index < had && !is_new[(index - path.base) as usize] {
                    self.read_data(block, &mut whole)?;
                    let used = inode.length - index as u64 * BLOCK as u64;
                    whole[used.min(BLOCK as u64) as usize..].fill(0);
                }
                whole[start..start + len].copy_from_slice(now);
                self.write_data(block, &whole)?;
                rest = later;
                start = 0;
            }
            if has_new {
                self.save_path(inode, &mut path)?;
            }
            next = part.end;
        }
        inode.length = inode.length.max(end);
        Ok(())
    }

    /// Give the file `inode`, whose number is `ino`, the length `len`, and write the
    /// inode with that and all else that has changed in it.
    pub(crate) fn resize(
        &mut self,
        ino: u32,
        inode: &mut Inode,
        len: u64,
    ) -> Result<(), &'static str> {
        if len > inode.length {
            self.clear_tail(inode)?;
        }
        let keep = blocks_in(len);
        let is_cut = len < inode.length || !inode.is_used;
        inode.length = len;
        if !is_cut {
            return self.write_inode(ino, inode);
        }
        let old = inode.pointers;
        for (index, block) in inode.pointers.iter_mut().enumerate() {
            if pointer_place(index).0 >= keep {
                *block = 0;
            }
        }
        self.write_inode(ino, inode)?;
        for (index, &block) in old.iter().enumerate() {
            let (base, depth) = pointer_place(index);
            self.cut(block, depth, base, keep)?;
        }
        self.save_bitmap()
    }

    /// Free what the pointer `block`, which leads to the blocks of a file from `base`
    /// through `depth` blocks of pointers, has from the block `keep` on.  When that is
    /// all, the pointer is gone from the disk already.
    fn cut(&mut self, block: u32, depth: u32, base: u32, keep: u32) -> Result<(), &'static str> {
        if block == 0 || base + FANOUT.pow(depth) <= keep {
            return Ok(());
        }
        if depth > 0 {
            let step = FANOUT.pow(depth - 1);
            let mut old = [0; BLOCK];
            self.read_data(block, &mut old)?;
            if base < keep {
                let mut new = old;
                for index in (keep - base).div_ceil(step)..FANOUT {
                    set_pointer(&mut new, index, 0);
                }
                if new != old {
                    self.write_data(block, &new)?;
                }
            }
            for index in 0..FANOUT {
                self.cut(pointer(&old, index), depth - 1, base + index * step, keep)?;
            }
        }
        if base >= keep { self.give_block(block) } else { Ok(()) }
    }
}
