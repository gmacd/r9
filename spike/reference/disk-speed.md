# How Plan 9's file servers make a disk fast, and saves safe

From the sources and manuals of Plan 9 (`~/code/r9/plan9`) and 9front (`~/code/r9/9front`), read on 2026-12-30.
Paths are under `sys/src/cmd` of either tree, kernel paths under `sys/src/9`, manual pages under `sys/man`; *(9f)* means 9front's.
No server was run or measured. **Inferred** marks what we conclude from the code and no document says.

- **kfs:** the old small server for one disk. `disk/kfs`: `iobuf.c`, `dentry.c`, `sub.c`, `main.c`, `con.c`, `9p2.c`, `9p12.c`, `devwren.c`; `4/kfs`, `8/kfscmd`.
- **cwfs:** a disk as the cache of a write-once store, or a plain disk. `cwfs` *(9f)*: `iobuf.c`, `dentry.c`, `sub.c`, `main.c`, `con.c`, `9p2.c`, `cw.c`,
  `wren.c`, `malloc.c`, `portdat.h`; `4/cwfs`, `8/fs`, `8/fsconfig`; the paper `sys/doc/fs` (`p5`, `p7`). The older fs kernel's own source is in neither tree.
- **fossil:** `fossil`: `cache.c`, `disk.c`, `file.c`, `source.c`, `fs.c`, `periodic.c`, `9p.c`, `9proc.c`, `9excl.c`, `9fsys.c`, `flfmt.c`; `4/fossil`, `8/fossilcons`; the paper
  `sys/doc/fossil.ms`. Venti matters here only as a place for old snapshots: a save never waits for it.

## Reads

| | kfs | cwfs | fossil |
|---|---|---|---|
| Block | chosen at format, 4 KB by default, 16 KB at most | fixed when compiled, 16 KB in most builds, else 4 or 8 | chosen at format, 8 KB by default |
| One request to the disk | one block | one block | one block |
| Read-ahead by the server | none; the hook for it is empty | yes, below | none found |
| Cache | a tenth of memory, 2 MB at most | a quarter of the free user memory *(9f)* | 1000 blocks, or a percentage of free memory |
| Requests served at once | one for each connection | 15 processes | up to 64 processes |

- Each has a single cache, for data, directories, pointer blocks and the superblock alike, with the least recently used block replaced. kfs and cwfs choose among the few
  buffers (about 5 and 8) that share a hash value. So a run of reads finds the directory entry and the pointer block in memory, and only data comes from the disk.
- **cwfs's read-ahead** (`dentry.c`, `main.c`): the server starts it, per open file.
  - A read of the first block does nothing, so that looking at the start of many files costs nothing more (`p5`).
  - The first read of the second block queues the next 300 KB, 18 blocks of 16 KB. Each further block in order queues one more, so the distance stays the same.
  - It stops at the first block that isn't there. A reader that starts elsewhere or jumps gets none. When the queue of 1000 is nearly full, requests are dropped.
  - One process reads the queued blocks into the cache. It takes up to 50 at a time and sorts them by address, but still reads block by block.
  - The paper gives other numbers, 110 blocks and steps of 100. The code of both trees has the ones above.
- fossil sorts all waiting reads and writes by address, in one sweep after another, in a queue of up to 100 for one disk process (`disk.c`).

## Writes

| | kfs | cwfs | fossil |
|---|---|---|---|
| Delayed | file data, lengths and times, a changed name or mode, the free list | the same | everything |
| At once, before the reply | a new directory entry, a remove, a truncation, new directory and pointer blocks, a pointer in the entry to a new block, any pointer changed in a pointer block | the same, but a pointer changed in a pointer block goes at once only if it leads to a directory's block | nothing |
| How long | about 10 s | about 10 s | about 1 s if a file's metadata changed, else 30 s |
| Order | none, but for what goes at once | none, but for what goes at once | by dependency, below |

- **kfs and cwfs:** a process writes one changed buffer for each hash value, then sleeps 1 s if more are left and 10 s if not (`iobuf.c`, `main.c`). A block changed many times in
  between is written once. A request also waits for the disk when the buffer it wants to reuse is a changed one.
- **fossil** uses soft updates (`cache.c`). A block that points to another waits until that one is written. If it must go earlier, a copy is written that has the old pointer in the new one's place, and
  the block stays marked as changed. The record that a block is allocated goes before the block, and a block is free again only after the pointer to it is gone on the disk.
  - Metadata of files is put into blocks each second, and if there was any the writer is woken. A write to a file is such a change, and so is a read, unless access times are off.
    The writer is also woken each 30 s and when a quarter of the cache is changed. It then writes up to 200 blocks, sorted by address.
  - A request waits only when the disk queue is full, when no buffer is free, or when the records of dependencies run out.
  - The paper says that changed blocks are limited to half of the cache. We found only the wake at a quarter, and no limit that is enforced.
- **The drive's own cache:** none of the three flushes it for a save, for `sync` or for `halt`. fossil asks for a flush only when it closes a file system, by an empty wstat on the disk's file
  (`disk.c`), and the kernel's disk device answers that without doing anything (`port/devsd.c`, both). Some drivers can flush (`pc/sdiahci.c`), on a raw command or a message to `ctl`.
- **sync** (console command) writes all changed blocks and returns. **halt** does so and then lets no request in; kfs also marks the disk as clean, and cwfs ends.
  `fshalt` (8) does this for all servers before a restart. A program can't ask for either through 9P, see *Surprises*.

## After a loss of power

| | kfs | cwfs | fossil |
|---|---|---|---|
| Lost | about the last 10 s of data | the same | the last seconds, up to about 30, or longer after many changes |
| At the start | checks if the disk is not marked clean: reports errors, rebuilds the free list | nothing | nothing |
| Repair | `check` with options, by hand | `check` by hand, or with a write-once store go back to the last dump | `check` by hand while it is halted |
| Promise | none | none; with a store the last dump can be had again | the paper: always consistent, no check needed |

- **kfs:** `4/kfs` says that it always checks at the start; the code skips that after a clean halt. If the first blocks aren't those of a file system it offers to format the disk.
- **kfs and cwfs** can write a pointer before the data it leads to. **Inferred:** after a cut a file can have the right length and what the block held before. Each block ends with a tag, its kind and its file.
  cwfs compares both on a read and gives an error; kfs compares only the kind there, so another file's old bytes can be read.
- **cwfs, inferred:** the free list is written later than the pointers and not rebuilt at the start. A block in use can so still be on the list, and be given to a second file.
- **fossil:** its paper also says that there is no `halt`; `8/fossilcons` and the code have one. A comment in `file.c` admits that a cut can leave a directory entry twice, when it grew and moved to
  another block. Its order holds only if the drive doesn't reorder what it has acknowledged (**inferred**: nothing between two writes flushes).
- Consistent means the structure. None promises that a file which was just saved is there, and none has a journal.

## Replacing a file

- **A rename onto a name that exists** is an error in `5/stat`, and in kfs, cwfs and fossil. 9front's newer `hjfs` and `gefs` refuse it too (`hjfs/fs2.c`, `gefs/fs.c`). A wstat is all or nothing, says the
  manual. It renames only within a directory.
- So **no request puts a new file in the place of an old one in one step**, and we found no private way around it in these servers.
- `mv` within a directory removes the target, then renames: between the two the name is gone. To another directory it copies and removes (`mv.c`).
- `cp`, `ed`, `sam` and `acme` call `create` on the name itself, which truncates the file that is there and then writes (`cp.c`, `ed.c`, `sam/io.c`, `acme/exec.c`). The qid's path, the mode and
  the owner stay. sam and acme first look whether the file was changed by another, and warn.
- **After a cut in the middle:** in kfs and cwfs the truncation is on the disk at once and the data up to 10 s later, so for that long the old text is gone and the new one not there. In
  fossil both are delayed; **inferred:** the old file, an empty one or part of the new one can be found.
- **OEXCL** never reaches the server: the kernel then sends only the create, which fails if the name exists, and doesn't fall back on open (`port/chan.c`, `5/open`).
- **ORCLOSE** removes the file when its fid is clunked. The mark is only in memory, so after a cut the file stays (**inferred**).
- **DMEXCL** lets one fid at a time have the file open. The lock is in memory, and lasts 5 minutes after the last use in all three.

## The kernel

| | Plan 9 | 9front |
|---|---|---|
| Data in a message, at most | 8192 bytes, and 24 for the header | 32768, and 24 |
| Large read or write of a program | cut into messages, one after another, each waits for its reply | the same, but for the read-ahead below |
| Cache of file data, only for `mount -C` | 1 MB of a file, up to 20 with much memory | 8 MB of a file, 256 MB in all |
| Page fault in a program's file | one page of 4 KB | as many pages as fit a message |

- The server's reply to open may lower the size for that file, `iounit`; 0 means no wish. kfs, cwfs and fossil give their message size less the header.
- Requests of several processes are in flight at once on one connection. Plan 9's `fcp` makes use of it: 16 processes copy pieces of 8 KB of one file (`fcp.c`).
- **The mount cache** (`port/cache.c`) is checked against the qid's version at each open, and not between. Writes go to the server at once, and into the cache too. Directories aren't
  cached. Both systems mount the root with `-C` (`lib/namespace`).
- **9front reads ahead in the mount driver** (`port/devmnt.c`), only for a mount with the cache. When a run of reads in order reaches two messages, it asks for as much ahead as the run is long, with at most
  8 messages in flight for a file and 8 for a connection. A jump ends the run. Plan 9's kernel has no read-ahead.
- **A program's text and data** are loaded on demand, by page faults (`port/fault.c`); exec itself reads only the header. Pages stay in memory after the program ends, until the memory is needed, and are found again by the
  file's qid and version (`port/segment.c`). So a second start reads the header and little else.
- **The disk device** (`port/devsd.c`) passes a read on as one request, of up to 2 MB, and keeps nothing. A part of a sector is written by reading it first.
- **SD cards** (`port/sdmmc.c`, `bcm/emmc.c`): one request is one command for many sectors and a stop command, also when it is small. A write waits until the card is no longer busy. Requests to a card go one at a time. A failed one is tried
  three times. Nothing was found that turns on a card's cache.

## Surprises

- `5/stat` lets an empty wstat mean: put this file on stable storage before the reply. kfs, cwfs and fossil all accept it and write nothing. cwfs and fossil even detect the case. Of the servers seen, `gefs` writes its changes out for it; `hjfs` was not looked at for this.
- No server asks the disk for more than a block at a time, though the device takes 2 MB. What makes them fast is the cache, large blocks, and that nobody waits for most writes.
- The tags of kfs and cwfs take a few bytes of each block, so what a block holds of a file is not a power of two, and reads of 8 KB in order drift across the blocks: with kfs's 4 KB most touch three.
- Plan 9 adds the header to 8192, so that a message holds whole pages and blocks.
- Reads cause writes, by the access time. All three can turn that off, and `8/kfscmd` advises it for laptops.
- kfs's rebuild of the free list is what makes it safe to write that list late. cwfs writes it late too, without the rebuild.

## What differs in r9

From `lib/diskfs`, `user/diskfs`, `port/src/devmnt.rs`, `port/src/devsd.rs`, `port/src/sd`, `port/src/proc/text.rs` and `spike/issues/S-91.md`, on this branch.

- **Disk:** an SD card, one request at a time. A write returns once the card has programmed it. The card's own cache is off, so a flush has nothing to do. The device cuts requests into pieces of 4096 bytes.
- **Server:** one process, one request at a time, blocks of 4096 bytes, one block to a request. It keeps no cache of inodes, pointer blocks or data, but for a block of the bitmap. Each read request reads the inode's
  block, then for each block of the file its pointer block, past the first 12, and the data.
- **Message:** 8192 bytes with the header, so 8168 of data. Reads in order are therefore not in line with blocks, and most touch three: up to 7 blocks read from the card for 8168 bytes.
- **Writes:** none is delayed. Each block is on the card before the next is written, and all before the reply. The order of writes is what keeps the disk repairable, and `diskfs -r` repairs it.
  Plan 9's servers wait for few blocks or none, and lose seconds of work for it.
- **Kernel:** it takes 256 requests in flight on a connection, but one process waits for one at a time. No mount cache, no read-ahead. The text of a program is read whole before it runs, and kept only while somebody runs it.
- **Replacing:** `cp`, `mv` and `ed` write a new file, put the old one aside, rename and remove, where Plan 9's truncate or remove. The old text survives a cut, which it may not there, at the cost of S-91 and the gap of S-92.
- **Measured on the board** (S-91): 1.4 MB/s through the file system and 6.4 MB/s from the card; a save of 2.7 KB takes 0.15 s for a new file, 0.47 s over an old one. For Plan 9 on such a card we have no figures.

## Not found or not sure

- Any promise in a manual of how much work a loss of power can cost. The times above are from the code, and grow under load.
- How cwfs behaves after a cut during a dump, or when its map from cache to store is older than the data: not followed to the end.
- Whether fossil can show a new name with old or no data after a cut, when a file is written and then renamed. The code records no order between the two that we saw.
