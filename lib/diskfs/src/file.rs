//! The blocks of files: the bitmap they are taken from, and the pointers that lead
//! to them.

use crate::fs::Fs;
use crate::layout::*;
use crate::{BLOCK, Block, Device, ERR_DAMAGED, ERR_FULL, ERR_STOPPED};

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

/// Where the pointers are that lead to one block of a file and to those next to it.
/// They are those of an inode to data, or those of a block, which an inode or a block
/// of pointers to such blocks leads to.
struct Path {
    /// The first block of the file that the pointers are for.
    base: u32,
    /// How many blocks they are for.
    len: u32,
    /// The block they are in: 0 when it has none yet, `None` when it is the inode.
    table_at: Option<u32>,
    /// The block that leads to that one, likewise, and `None` too when the inode does.
    outer_at: Option<u32>,
}

impl Path {
    /// Which pointer of the block `outer_at` leads to the block `table_at`.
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
            self.write_bitmap_block(self.bitmap.at)?;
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

    /// Put the pointers of the file `inode` that lead to its block `index` in `table`,
    /// and give where they are.
    fn path(&mut self, inode: &Inode, index: u32, table: &mut Block) -> Result<Path, &'static str> {
        let mut path = Path { base: 0, len: DIRECT as u32, table_at: None, outer_at: None };
        let Some(beyond) = index.checked_sub(DIRECT as u32) else {
            table.fill(0);
            for (index, &block) in (0..).zip(&inode.pointers[..DIRECT]) {
                set_pointer(table, index, block);
            }
            return Ok(path);
        };
        path.base = index - beyond % FANOUT;
        path.len = FANOUT;
        let mut table_at = inode.pointers[DIRECT];
        if beyond >= FANOUT {
            let outer_at = inode.pointers[DIRECT + 1];
            self.read_or_zero(outer_at, table)?;
            path.outer_at = Some(outer_at);
            table_at = pointer(table, path.outer_index());
        }
        self.read_or_zero(table_at, table)?;
        path.table_at = Some(table_at);
        Ok(path)
    }

    /// Read the block `block` as [`read_data`](Fs::read_data) does, or zeros when it is 0.
    fn read_or_zero(&mut self, block: u32, table: &mut Block) -> Result<(), &'static str> {
        if block == 0 {
            table.fill(0);
            return Ok(());
        }
        self.read_data(block, table)
    }

    /// Write the pointers `table`, which [`path`](Fs::path) gave for `path`, to where
    /// they are, all but those of the inode, which `inode` is given.  A block of pointers
    /// that was not there is one of `taken`.  What `table` has is lost.
    fn save_path(
        &mut self,
        inode: &mut Inode,
        path: &Path,
        taken: [u32; 2],
        table: &mut Block,
    ) -> Result<(), &'static str> {
        let Some(table_at) = path.table_at else {
            for (index, block) in (0..).zip(&mut inode.pointers[..DIRECT]) {
                *block = pointer(table, index);
            }
            return Ok(());
        };
        self.must_undo |= table_at != 0;
        let new_at = if table_at == 0 { taken[0] } else { table_at };
        self.write_data(new_at, table)?;
        let Some(outer_at) = path.outer_at else {
            inode.pointers[DIRECT] = new_at;
            return Ok(());
        };
        if table_at == 0 {
            self.read_or_zero(outer_at, table)?;
            self.must_undo |= outer_at != 0;
            set_pointer(table, path.outer_index(), new_at);
            let outer_at = if outer_at == 0 { taken[1] } else { outer_at };
            self.write_data(outer_at, table)?;
            inode.pointers[DIRECT + 1] = outer_at;
        }
        Ok(())
    }

    /// The disk's block for the block `index` of the file `inode`, or 0 when it has
    /// none.  What `data` has is lost: the pointers are read to it.
    pub(crate) fn lookup(
        &mut self,
        inode: &Inode,
        index: u32,
        data: &mut Block,
    ) -> Result<u32, &'static str> {
        if let Some(&block) = inode.pointers[..DIRECT].get(index as usize) {
            return Ok(block);
        }
        let path = self.path(inode, index, data)?;
        Ok(pointer(data, index - path.base))
    }

    /// Copy the block `index` of the file `inode` to `data`.
    pub(crate) fn read_file_block(
        &mut self,
        inode: &Inode,
        index: u32,
        data: &mut Block,
    ) -> Result<(), &'static str> {
        let block = self.lookup(inode, index, data)?;
        self.read_or_zero(block, data)
    }

    /// Fail unless there is room for what the file `inode` lacks of its blocks `first`
    /// through `last`.
    #[inline(never)]
    pub(crate) fn check_room(
        &mut self,
        inode: &Inode,
        first: u32,
        last: u32,
    ) -> Result<(), &'static str> {
        let mut need = 0;
        let mut has_outer = false;
        let mut next = first;
        let mut table = [0; BLOCK];
        while next <= last {
            let path = self.path(inode, next, &mut table)?;
            let stop = (last + 1).min(path.base + path.len);
            let lacks = |index: &u32| pointer(&table, index - path.base) == 0;
            need += (next..stop).filter(lacks).count();
            need += (path.table_at == Some(0)) as usize;
            need += (path.outer_at == Some(0) && !has_outer) as usize;
            has_outer = path.outer_at.is_some();
            next = stop;
        }
        if need > self.free as usize { Err(ERR_FULL) } else { Ok(()) }
    }

    /// Zero what the last block of the file `inode` has after its end.
    #[inline(never)]
    fn clear_tail(&mut self, inode: &Inode) -> Result<(), &'static str> {
        let used = (inode.length % BLOCK as u64) as usize;
        if used == 0 {
            return Ok(());
        }
        let mut data = [0; BLOCK];
        let block = self.lookup(inode, blocks_in(inode.length) - 1, &mut data)?;
        if block == 0 {
            return Ok(());
        }
        self.read_data(block, &mut data)?;
        if data[used..].iter().any(|&byte| byte != 0) {
            data[used..].fill(0);
            self.write_data(block, &data)?;
        }
        Ok(())
    }

    /// Fail unless there is room for `len` bytes, not 0, at `offset` of the file `inode`, and
    /// have zeros after its end if it is to grow.  This changes nothing that the file has.
    pub(crate) fn make_room(
        &mut self,
        inode: &Inode,
        offset: u64,
        len: usize,
    ) -> Result<(), &'static str> {
        let first = (offset / BLOCK as u64) as u32;
        self.check_room(inode, first, blocks_in(offset + len as u64) - 1)?;
        if first >= blocks_in(inode.length) {
            self.clear_tail(inode)?;
        }
        Ok(())
    }

    /// Write `data` at `offset` of the file `inode`, which [`make_room`](Fs::make_room) was
    /// called for.  All is on the disk then but the inode.
    pub(crate) fn store(
        &mut self,
        inode: &mut Inode,
        offset: u64,
        data: &[u8],
    ) -> Result<(), &'static str> {
        self.store_blocks(inode, offset, data)?;
        inode.length = inode.length.max(offset + data.len() as u64);
        Ok(())
    }

    /// The part of [`store`](Fs::store) that writes `data` and the pointers to it.  It is
    /// apart so that its two blocks are not on the stack with those of the rest.
    #[inline(never)]
    fn store_blocks(
        &mut self,
        inode: &mut Inode,
        offset: u64,
        data: &[u8],
    ) -> Result<(), &'static str> {
        let first = (offset / BLOCK as u64) as u32;
        let stop = blocks_in(offset + data.len() as u64);
        let had = blocks_in(inode.length);
        let mut rest = data;
        let mut start = (offset % BLOCK as u64) as usize;
        let mut next = first;
        let mut table = [0; BLOCK];
        let mut whole = [0; BLOCK];
        while next < stop {
            let path = self.path(inode, next, &mut table)?;
            let part = next..stop.min(path.base + path.len);
            let is_new = |table: &Block, index| pointer(table, index - path.base) == 0;
            let new_ends = [is_new(&table, next), is_new(&table, part.end - 1)];
            let mut has_new = false;
            for index in part.clone() {
                if is_new(&table, index) {
                    set_pointer(&mut table, index - path.base, self.take_block()?);
                    has_new = true;
                }
            }
            let mut taken = [0; 2];
            for (at, taken) in [path.table_at, path.outer_at].into_iter().zip(&mut taken) {
                if at == Some(0) {
                    *taken = self.take_block()?;
                }
            }
            self.save_bitmap()?;
            for index in part.clone() {
                let block = pointer(&table, index - path.base);
                let len = rest.len().min(BLOCK - start);
                let (now, later) = rest.split_at(len);
                if len < BLOCK {
                    let is_new = new_ends[(index != next) as usize];
                    let used = inode.length.saturating_sub(index as u64 * BLOCK as u64);
                    if index < had && !is_new {
                        self.read_data(block, &mut whole)?;
                        whole[used.min(BLOCK as u64) as usize..].fill(0);
                    } else {
                        whole.fill(0);
                    }
                }
                whole[start..start + len].copy_from_slice(now);
                self.must_undo |= index as u64 * BLOCK as u64 + (start as u64) < inode.length;
                self.write_data(block, &whole)?;
                rest = later;
                start = 0;
            }
            if has_new {
                self.save_path(inode, &path, taken, &mut table)?;
            }
            next = part.end;
        }
        Ok(())
    }

    /// Give the file `inode`, whose number is `ino`, the length `len`, and write the
    /// inode with that and all else that has changed in it.  What must be read to take the blocks
    /// after the end out of the file is read first, so that a disk that can't leaves it as it is.
    pub(crate) fn resize(
        &mut self,
        ino: u32,
        inode: &mut Inode,
        len: u64,
    ) -> Result<(), &'static str> {
        if len > inode.length {
            self.clear_tail(inode)?;
        }
        let is_cut = len < inode.length || !inode.is_used;
        inode.length = len;
        if !is_cut {
            return self.write_inode(ino, inode);
        }
        self.end_at_length(ino, inode)
    }

    /// Take the blocks after the end of the file `inode`, whose number is `ino`, out of it, and
    /// write the inode.
    pub(crate) fn end_at_length(
        &mut self,
        ino: u32,
        inode: &mut Inode,
    ) -> Result<(), &'static str> {
        let keep = blocks_in(inode.length);
        let old = inode.pointers;
        for (index, &block) in old.iter().enumerate() {
            let (base, depth) = pointer_place(index);
            self.check_cut(block, depth, base, keep)?;
        }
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

    /// Read the blocks of pointers that a [`cut`](Fs::cut) changes, which are those with blocks both
    /// before and after `keep`.
    #[inline(never)]
    fn check_cut(
        &mut self,
        mut block: u32,
        mut depth: u32,
        mut base: u32,
        keep: u32,
    ) -> Result<(), &'static str> {
        let mut table = [0; BLOCK];
        while block != 0 && depth > 0 && base < keep && base + FANOUT.pow(depth) > keep {
            self.read_data(block, &mut table)?;
            depth -= 1;
            let index = (keep - base) / FANOUT.pow(depth);
            block = pointer(&table, index);
            base += index * FANOUT.pow(depth);
        }
        Ok(())
    }

    /// Free what the pointer `block`, which leads to the blocks of a file from `base`
    /// through `depth` blocks of pointers, has from the block `keep` on.  When that is
    /// all, the pointer is gone from the disk already.
    fn cut(&mut self, block: u32, depth: u32, base: u32, keep: u32) -> Result<(), &'static str> {
        if block == 0 || base + FANOUT.pow(depth) <= keep {
            return Ok(());
        }
        if depth > 0 {
            self.cut_below(block, depth, base, keep)?;
        }
        if base >= keep { self.give_block(block) } else { Ok(()) }
    }

    /// The part of [`cut`](Fs::cut) for what the block of pointers `block` leads to.  One that
    /// stays in the file and can't be read has pointers past the end, which would show old bytes when
    /// the file grows: then all changes end.
    #[inline(never)]
    fn cut_below(
        &mut self,
        block: u32,
        depth: u32,
        base: u32,
        keep: u32,
    ) -> Result<(), &'static str> {
        let step = FANOUT.pow(depth - 1);
        let mut table = [0; BLOCK];
        self.read_data(block, &mut table).inspect_err(|_| self.is_stopped |= base < keep)?;
        if base < keep {
            self.cut_pointers(block, &table, (keep - base).div_ceil(step))?;
        }
        for index in 0..FANOUT {
            self.cut(pointer(&table, index), depth - 1, base + index * step, keep)?;
        }
        Ok(())
    }

    /// Write the block of pointers `block`, which has `table`, without those from `from`
    /// on.  The memory of the bitmap is used for that, which saves a block of stack.
    fn cut_pointers(&mut self, block: u32, table: &Block, from: u32) -> Result<(), &'static str> {
        let (kept, gone) = table.split_at(4 * from as usize);
        if gone.iter().all(|&byte| byte == 0) {
            return Ok(());
        }
        self.save_bitmap()?;
        self.bitmap.at = 0;
        self.bitmap.bits[..kept.len()].copy_from_slice(kept);
        self.bitmap.bits[kept.len()..].fill(0);
        self.write_bitmap_block(block)
    }

    /// Write the memory of the bitmap to the block `at`.
    fn write_bitmap_block(&mut self, at: u32) -> Result<(), &'static str> {
        if self.is_stopped {
            return Err(ERR_STOPPED);
        }
        self.dev.write(at, &self.bitmap.bits).inspect_err(|_| self.is_stopped = true)
    }
}
