//! What is on the disk: where each part is, and the bytes of a superblock, an
//! inode and a directory slot.

use ninep::{DMAPPEND, DMDIR, DMEXCL, DMTMP};

use crate::{BLOCK, Block, ERR_BADNAME, ERR_BADOWNER, ERR_DAMAGED, ERR_FORMAT, ERR_SMALL, SECTOR};

/// The most bytes in a name.
pub const NAME_MAX: usize = 255;

/// The most bytes in the name of a user or group.
pub const OWNER_MAX: usize = 27;

/// The fewest blocks of a file system.
pub const BLOCKS_MIN: u32 = 8;

/// The blocks of a disk for each inode.
pub const BLOCKS_PER_INODE: u32 = 4;

/// The permission bits of a mode.
pub(crate) const PERMS: u32 = 0o777;

/// The mode bits a file can have besides [`DMDIR`].
pub(crate) const MODES: u32 = PERMS | DMAPPEND | DMEXCL | DMTMP;

/// The block of the superblock.
pub(crate) const SUPER: u32 = 1;

/// The block the bitmap starts at.
pub(crate) const BITMAP: u32 = 2;

/// The bits of one block of the bitmap.
pub(crate) const BITS: u32 = 8 * BLOCK as u32;

/// The bytes of an inode.
pub(crate) const INODE_LEN: usize = 256;

/// The inodes of one block.
pub(crate) const INODES: u32 = (BLOCK / INODE_LEN) as u32;

/// The inode of the root.
pub(crate) const ROOT_INO: u32 = 1;

/// The bytes of a directory slot, those of a sector.
pub(crate) const SLOT_LEN: usize = SECTOR;

/// The slots of one block.
pub(crate) const SLOTS: u32 = (BLOCK / SLOT_LEN) as u32;

/// The pointers of an inode to blocks of data.
pub(crate) const DIRECT: usize = 12;

/// All the pointers of an inode: the last two are to one block of pointers, and to
/// a block of pointers to blocks of pointers.
pub(crate) const POINTERS: usize = DIRECT + 2;

/// The pointers of one block.
pub(crate) const FANOUT: u32 = (BLOCK / 4) as u32;

/// The most blocks of a file.
pub(crate) const FILE_BLOCKS: u32 = DIRECT as u32 + FANOUT + FANOUT * FANOUT;

/// The most bytes in a file.
pub const FILE_MAX: u64 = FILE_BLOCKS as u64 * BLOCK as u64;

const MAGIC: &[u8; 8] = b"r9diskfs";
const FORMAT: u32 = 2;

/// The bytes of the superblock its sum is taken of.
const SUM_AT: usize = 36;

const UID_AT: usize = 36;
const POINTERS_AT: usize = UID_AT + 3 * (OWNER_MAX + 1);
const NAME_AT: usize = 5;

const _: () = assert!(POINTERS_AT + 4 * POINTERS <= INODE_LEN);
const _: () = assert!(NAME_AT + NAME_MAX <= SLOT_LEN);
const _: () = assert!(SECTOR.is_multiple_of(INODE_LEN) && BLOCK.is_multiple_of(SECTOR));

pub(crate) fn get(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

pub(crate) fn put(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

/// The pointer `index` of a block of them.
pub(crate) fn pointer(table: &Block, index: u32) -> u32 {
    get(table, 4 * index as usize)
}

pub(crate) fn set_pointer(table: &mut Block, index: u32, block: u32) {
    put(table, 4 * index as usize, block);
}

/// The blocks that `len` bytes take.
pub(crate) fn blocks_in(len: u64) -> u32 {
    len.div_ceil(BLOCK as u64) as u32
}

/// The first block of a file that the pointer `index` of its inode leads to, and
/// how many blocks of pointers are on the way.
pub(crate) fn pointer_place(index: usize) -> (u32, u32) {
    match index.checked_sub(DIRECT) {
        None => (index as u32, 0),
        Some(0) => (DIRECT as u32, 1),
        Some(_) => (DIRECT as u32 + FANOUT, 2),
    }
}

/// Where the parts of a file system are, which its size alone decides.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Layout {
    /// All the blocks, the first and the last included.
    pub blocks: u32,
    /// The inodes, of which number 0 is never used.
    pub inodes: u32,
    /// The first block of the inodes.
    pub table: u32,
    /// The first block that a file can have.
    pub data: u32,
}

impl Layout {
    /// The layout of `blocks` blocks, or an error when they are too few.
    pub fn new(blocks: u32) -> Result<Layout, &'static str> {
        if blocks < BLOCKS_MIN {
            return Err(ERR_SMALL);
        }
        let inodes = (blocks / BLOCKS_PER_INODE).next_multiple_of(INODES);
        let table = BITMAP + blocks.div_ceil(BITS);
        Ok(Layout { blocks, inodes, table, data: table + inodes / INODES })
    }

    /// The block of the second superblock.
    pub(crate) fn copy(&self) -> u32 {
        self.blocks - 1
    }

    /// Whether a file can have `block`.
    pub(crate) fn is_data(&self, block: u32) -> bool {
        (self.data..self.copy()).contains(&block)
    }

    /// The block of the inode `ino` and where in it that is.
    pub(crate) fn inode_place(&self, ino: u32) -> (u32, usize) {
        (self.table + ino / INODES, (ino % INODES) as usize * INODE_LEN)
    }

    /// The bytes of a superblock that are not zero: the rest are.
    fn encode_front(&self) -> [u8; SUM_AT + 4] {
        let mut front = [0; SUM_AT + 4];
        front[..8].copy_from_slice(MAGIC);
        let fields =
            [FORMAT, BLOCK as u32, self.blocks, self.inodes, BITMAP, self.table, self.data];
        for (index, field) in fields.into_iter().enumerate() {
            put(&mut front, 8 + 4 * index, field);
        }
        let sum = sum(&front[..SUM_AT]);
        put(&mut front, SUM_AT, sum);
        front
    }

    /// Make `block` a superblock.
    pub(crate) fn encode_to(&self, block: &mut Block) {
        block.fill(0);
        block[..SUM_AT + 4].copy_from_slice(&self.encode_front());
    }

    /// Whether `block` is what [`encode_to`](Layout::encode_to) makes.
    pub(crate) fn is_encoded(&self, block: &Block) -> bool {
        let (front, rest) = block.split_at(SUM_AT + 4);
        front == self.encode_front() && rest.iter().all(|&byte| byte == 0)
    }

    /// The layout the superblock `block` gives, for a disk of `count` blocks.
    pub(crate) fn decode(block: &Block, count: u32) -> Result<Layout, &'static str> {
        let layout = Layout::new(get(block, 16)).map_err(|_| ERR_FORMAT)?;
        if layout.blocks <= count && layout.is_encoded(block) {
            Ok(layout)
        } else {
            Err(ERR_FORMAT)
        }
    }
}

/// The FNV-1a hash of `bytes`.
fn sum(bytes: &[u8]) -> u32 {
    bytes.iter().fold(0x811c_9dc5, |sum, &b| (sum ^ b as u32).wrapping_mul(0x0100_0193))
}

/// Text of at most `N` bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Text<const N: usize> {
    len: u8,
    bytes: [u8; N],
}

/// The name of a user or group.
pub(crate) type Owner = Text<OWNER_MAX>;

impl<const N: usize> Text<N> {
    const EMPTY: Text<N> = Text { len: 0, bytes: [0; N] };

    /// The text at the front of `bytes`: its length and then its bytes.
    fn decode(bytes: &[u8]) -> Option<Text<N>> {
        let (&len, bytes) = bytes.split_first()?;
        let mut text = Text { len, bytes: [0; N] };
        text.bytes.get_mut(..len as usize)?.copy_from_slice(bytes.get(..len as usize)?);
        core::str::from_utf8(&text.bytes[..len as usize]).ok()?;
        Some(text)
    }

    fn encode(&self, bytes: &mut [u8]) {
        bytes[0] = self.len;
        bytes[1..=N].copy_from_slice(&self.bytes);
    }

    fn new(text: &str) -> Option<Text<N>> {
        let mut bytes = [0; N];
        bytes.get_mut(..text.len())?.copy_from_slice(text.as_bytes());
        Some(Text { len: u8::try_from(text.len()).ok()?, bytes })
    }

    pub(crate) fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len as usize]).unwrap_or("")
    }
}

/// The name `name` of a user or group, or an error when it is empty, too long or
/// has a control character in it.
pub(crate) fn owner(name: &str) -> Result<Owner, &'static str> {
    if name.is_empty() || name.bytes().any(|b| b.is_ascii_control()) {
        return Err(ERR_BADOWNER);
    }
    Owner::new(name).ok_or(ERR_BADOWNER)
}

/// Fail unless a file can be called `name`.
pub(crate) fn check_name(name: &str) -> Result<(), &'static str> {
    let is_bad = |b: u8| b == b'/' || b.is_ascii_control();
    if matches!(name, "" | "." | "..") || name.len() > NAME_MAX || name.bytes().any(is_bad) {
        return Err(ERR_BADNAME);
    }
    Ok(())
}

/// A file or directory, without its name.  One that is free keeps its generation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Inode {
    pub(crate) mode: u32,
    /// How often the inode has been given to a new file.
    pub(crate) generation: u32,
    pub(crate) version: u32,
    pub(crate) is_used: bool,
    pub(crate) atime: u32,
    pub(crate) mtime: u32,
    pub(crate) length: u64,
    /// The inode of the directory the file is in.
    pub(crate) parent: u32,
    pub(crate) uid: Owner,
    pub(crate) gid: Owner,
    pub(crate) muid: Owner,
    pub(crate) pointers: [u32; POINTERS],
}

impl Inode {
    pub(crate) fn free(generation: u32) -> Inode {
        Inode {
            mode: 0,
            generation,
            version: 0,
            is_used: false,
            atime: 0,
            mtime: 0,
            length: 0,
            parent: 0,
            uid: Owner::EMPTY,
            gid: Owner::EMPTY,
            muid: Owner::EMPTY,
            pointers: [0; POINTERS],
        }
    }

    pub(crate) fn is_dir(&self) -> bool {
        self.mode & DMDIR != 0
    }

    /// The path of the qid of the file, whose inode is `ino`.
    pub(crate) fn id(&self, ino: u32) -> u64 {
        (self.generation as u64) << 32 | ino as u64
    }

    /// Write the inode over the [`INODE_LEN`] bytes of `bytes`.
    pub(crate) fn encode(&self, bytes: &mut [u8]) {
        bytes.fill(0);
        put(bytes, 4, self.generation);
        if !self.is_used {
            return;
        }
        put(bytes, 0, self.mode);
        put(bytes, 8, self.version);
        put(bytes, 12, 1);
        put(bytes, 16, self.atime);
        put(bytes, 20, self.mtime);
        bytes[24..32].copy_from_slice(&self.length.to_le_bytes());
        put(bytes, 32, self.parent);
        for (index, owner) in [self.uid, self.gid, self.muid].iter().enumerate() {
            owner.encode(&mut bytes[UID_AT + index * (OWNER_MAX + 1)..]);
        }
        for (index, &block) in self.pointers.iter().enumerate() {
            put(bytes, POINTERS_AT + 4 * index, block);
        }
    }

    /// The inode in `bytes`, on a disk laid out as `layout`, or an error when it is
    /// not one.  Its pointers are not looked at.
    pub(crate) fn decode(bytes: &[u8], layout: &Layout) -> Result<Inode, &'static str> {
        let mut inode = Inode::free(get(bytes, 4));
        match get(bytes, 12) {
            0 => return Ok(inode),
            1 => inode.is_used = true,
            _ => return Err(ERR_DAMAGED),
        }
        inode.mode = get(bytes, 0);
        inode.version = get(bytes, 8);
        inode.atime = get(bytes, 16);
        inode.mtime = get(bytes, 20);
        inode.length = get(bytes, 24) as u64 | (get(bytes, 28) as u64) << 32;
        inode.parent = get(bytes, 32);
        let name = |index| {
            let name = Owner::decode(&bytes[UID_AT + index * (OWNER_MAX + 1)..]);
            name.filter(|name| owner(name.as_str()).is_ok()).ok_or(ERR_DAMAGED)
        };
        inode.uid = name(0)?;
        inode.gid = name(1)?;
        inode.muid = name(2)?;
        for (index, block) in inode.pointers.iter_mut().enumerate() {
            *block = get(bytes, POINTERS_AT + 4 * index);
        }
        let is_length = if inode.is_dir() {
            inode.length.is_multiple_of(BLOCK as u64)
                && inode.length <= layout.blocks as u64 * BLOCK as u64
        } else {
            true
        };
        let is_good = is_length
            && inode.length <= FILE_MAX
            && inode.mode & !(DMDIR | MODES) == 0
            && (1..layout.inodes).contains(&inode.parent);
        if is_good { Ok(inode) } else { Err(ERR_DAMAGED) }
    }
}

/// The name of a file in its directory, and its inode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Entry {
    pub(crate) ino: u32,
    name: Text<NAME_MAX>,
}

impl Entry {
    /// An entry for a name that [`check_name`] allows.
    pub(crate) fn new(ino: u32, name: &str) -> Result<Entry, &'static str> {
        check_name(name)?;
        Ok(Entry { ino, name: Text::new(name).ok_or(ERR_BADNAME)? })
    }

    pub(crate) fn name(&self) -> &str {
        self.name.as_str()
    }

    pub(crate) fn encode(&self) -> [u8; SLOT_LEN] {
        let mut bytes = [0; SLOT_LEN];
        put(&mut bytes, 0, self.ino);
        self.name.encode(&mut bytes[NAME_AT - 1..]);
        bytes
    }

    /// The entry in the slot `index` of the block `block` of a directory, `None`
    /// when the slot is free, or an error when it is neither.
    pub(crate) fn decode(
        block: &Block,
        index: u32,
        layout: &Layout,
    ) -> Result<Option<Entry>, &'static str> {
        let bytes = &block[index as usize * SLOT_LEN..][..SLOT_LEN];
        let ino = get(bytes, 0);
        if ino == 0 {
            return Ok(None);
        }
        let name = Text::decode(&bytes[NAME_AT - 1..]).ok_or(ERR_DAMAGED)?;
        if ino >= layout.inodes || check_name(name.as_str()).is_err() {
            return Err(ERR_DAMAGED);
        }
        Ok(Some(Entry { ino, name }))
    }
}
