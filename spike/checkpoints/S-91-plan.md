# The plan for S-91, S-90 and S-92: files on the disk

2026-12-30, on `spike/s91-speed` from 153195e. Step 1 is made; the others wait for the user's answer. What Plan 9's servers do is in `reference/disk-speed.md`.

## Where the time goes

Counted on raspi4b in QEMU with the image of a card, by QEMU's trace of the card's commands and by `ratrace` on `diskfs`. Each request is one block of 4096 bytes. An empty command has 42 reads and 2 writes, for the shell's history, which are taken off here.

| | reads of the card | writes | on the board, 375eaea | wanted |
|---|---|---|---|---|
| start `ed`, 270 KB (66 blocks) | 255 | 1 | 0.18 s | 0.1 s |
| save 2.7 KB as a new file | 166 | 6 | 0.14 s | 0.2 s |
| save it over the old one | 540 | 18 | 0.47 s | 0.2 s |
| read 958 KB (234 blocks) | 946 | 1 | 0.68 s | |

- **The reads are the time.** 0.7 ms for a read and 4.5 ms for a write explain all four figures of the board to a few hundredths of a second. The two numbers are fitted, not measured.
- **Nearly all are of blocks that were just read.** `diskfs` keeps nothing but a block of the bitmap. The 540 reads of a save are of about ten blocks. Each message reads the inode's block again, and each block of a file past the twelfth reads its block of pointers again.
- **A save over a file is about 130 messages,** the history's included. Each of the 20 or so times that a path is looked up takes five or six of them, and up to 14 to 22 reads.
- **Flushes cost nothing here.** Each write waits until the card has stored it, and `flush` then has nothing to do. So the number of writes is what counts.
- Each program that is started and each directory that is read costs a write, for the time of the last access.
- S-95 changes none of these counts, only the time of the processor for each message. It is in the base; its effect is to be seen on the board.

## Step 1: a cache in `diskfs`

A cache of blocks between the file system and the card, the least recently used one replaced. Every write goes to the card at once, as now, and into the cache after that. So the order of the writes is the same, and so is what a loss of power can do. The recorded requests, played against caches of several sizes, history included:

| reads left, with a cache of | none | 16 blocks | 64 | 256 |
|---|---|---|---|---|
| start `ed` | 297 | 62 | 59 | 58 |
| the same again | 297 | 68 | 63 | 0 |
| save a new file | 208 | 6 | 5 | 0 |
| save over the old one | 582 | 0 | 0 | 0 |
| read 958 KB | 988 | 235 | 235 | 234 |
| the check at the start | 1100 | 347 | 334 | 329 |

**Proposed: 256 blocks, 1 MB,** for each disk that is served. By the fitted times, not yet seen:

| | now | expected | wanted |
|---|---|---|---|
| start `ed` | 0.18 s | 0.05 s | 0.1 s |
| save over a file | 0.47 s | 0.08 s | 0.2 s |
| save a new file | 0.14 s | 0.03 s | 0.2 s |
| read | 1.4 MB/s | 5 to 6 MB/s | |

This alone should reach both aims. A block is changed in the cache only once its write has succeeded; after one that failed it is dropped, and read from the card again.

**When there is little memory**, the server takes the largest of 256, 128, 64, 32 and 16 blocks that leaves 512 KB, and none if even 16 don't. The spare is needed: a server that took the last pages died when it wrote to one that it shared with its parent. It is looked for and not kept, so another program can take it in between. On virt with 256 MB the disk is served from about 575 free pages up; at 570 to 574 it varies from start to start, as before the cache.

To see whether there is room the server takes the memory and gives it back, since the kernel doesn't tell how much is free. If there isn't, nobody has any for a moment, and another program that needs some just then is refused it or ends. It looks from the least up, so that this happens at most once before the check and once after. It makes this rarer and doesn't end it: only the kernel could say what is free (S-121).

**A program that writes to the partition past `diskfs`** would leave the cache wrong. For a disk it can't: `devsd` refuses to open a partition for writing while another program has it, or one that overlaps it, open for that. So `prep` can't change a partition in use, and `diskfs -f` and `cp` to it fail with "file in use". The cache makes nothing worse there. `cargo xtask mkfs` runs on the host, with the machine off. Two cases are left:

- A file that isn't a partition, given to `diskfs` to serve, has no such guard. To write to it meanwhile was wrong before too, as a block of the bitmap is kept and a change could be half made. It is now wrong for reads as well. The manual says so.
- A card that is changed for another while it is served. The new card has not been set up and should answer no request, so reads of what isn't in the cache and all writes should fail, as before. Files that are in the cache can still be read. This follows from the driver, which never sets a card up again; it has not been tried on the board.

## Step 2: a rename that takes the place of a file (S-92, S-90)

9P has none, and no server of Plan 9 has one: a rename to a name that exists is an error. It must stay one, as programs rely on it. So it needs a way to ask for it:

| | How it is asked for | For | Against |
|---|---|---|---|
| **A, proposed** | a wstat with the name `/speed` | no file can have such a name, so every other server refuses it and changes nothing; the program then does as today | our own addition to 9P |
| B | every rename replaces | nothing new in the protocol | against the manual; a program that counts on the error loses a file |
| C | a file `ctl` in the server | plain | two files to name in a text, and a file in each tree that isn't the user's |

`diskfs` and `ramfs` both get it, and `path_replace` asks for it first.

**On the disk**, each a write of its own, in this order: the slot of the new file's other name is cleared; the slot of the old file gets the new one's inode; the old file is freed as in a remove; the directory's inode. A slot is in one sector, so the name leads to the old file or the new one at every moment, and is never missing.

- A cut after the first write leaves a new file without a name, and after the second an old one. `-r` knows and removes such files already, so no new kind of damage comes.
- `name.~old` is no longer made on `diskfs`. `-r` goes on putting back those that are there from before, and other servers still need it.
- Two programs that replace one file no longer get in each other's way: the last one stays.
- About 12 writes in place of 18, and far fewer messages.

**What is left of S-90** is `name.~PID.N` after a cut while the new file is written. Proposed: the new file is made with 9P's mark for temporary files, `DMTMP`, which `diskfs` keeps already. The replacement takes the mark away, for one more write, between the first and the second one above. `-r` then removes files that have the mark and a name of the form `~PID.N`, both, so no file that a user made goes. The other way is to leave S-90 as it is.

## Step 3: the time of the last access

Proposed: `diskfs` writes it only if the one that is there is older than the last change or than a day. That saves a write for most program starts and two for each save. The other ways are never to write it, or to leave it.

## Not proposed now

- **Delayed writes.** Plan 9's servers answer before the data is on the disk, and lose up to 10 to 30 s of work. `powertest` promises that what was said to be saved is there.
- **Read-ahead and larger requests.** With the cache a file is read at nearly the 6.4 MB/s that the card gives in pieces of 4096 bytes. The section below says what more would take. To be chosen once the board has shown step 1.
- **Messages of 8192 bytes and the header**, as Plan 9 has. Ours hold 8168 bytes of data, so reads drift across the blocks; with the cache that costs nothing at the card.

## Larger requests and the bus: what they would take

For the choice after the board has shown step 1. No code yet.

**Where the time of a request goes.** The board read 8 MiB past the file system in 1.31 s, which is 0.64 ms for each request of 4096 bytes. On four lines at 25 MHz the data with its checksums takes 0.33 ms of that. The other 0.31 ms are the command, the card's own delay, the copying through the controller's port, the interrupts and the system call. That split is computed, not measured, and part of the 0.31 ms grows with the length, so the figures below are the best case. The column for 50 MHz takes it that the 0.31 ms stay as they are, which only the board can show:

| bytes in a request | at 25 MHz | at 50 MHz |
|---|---|---|
| 4096, as now | 6.4 MB/s, measured | 8.7 |
| 8192 | 8.4 | 12.8 |
| 16 KB | 10.0 | 16.8 |
| 32 KB | 11.0 | 20.0 |
| 64 KB | 11.6 | 22.0 |

At 25 MHz the bus itself ends at 12.3 MB/s. So 16 KB gets most of what larger requests can give, and only the clock gives more. For the 235 blocks of the 958 KB: 0.15 s now by this count, 0.10 s in pieces of 16 KB, 0.06 s with 50 MHz too. For `ed`, 61 blocks: 0.04, 0.03 and 0.02 s, before what the processor does.

**What limits a request today**, from the card up:

| Where | The limit | What a larger one takes |
|---|---|---|
| the SD driver | none of its own: it reads any number of blocks with one command (`Geometry::check` stops it at `PIECE`) | nothing; one transfer holds the card for longer, 1.3 ms for 16 KB |
| the virtio driver | one page for each request, checked when it is built | a list of pages for each request, or it goes on in pages |
| `devsd` | `PIECE`, 4096 bytes, and a buffer of that size for each disk's writers | the limit given by each driver. The buffer serves only parts of sectors, so it need not grow |
| a system call | `IOUNIT`, 8192 bytes, through a buffer from the heap | 16 KB or more for every read and write, or for disks only. The largest part, as pipes, `devmnt` and the message size go by it |
| `diskfs` | asks for one block at a time (`Device::read`) | a read of several blocks in `Device`; to find how many of a file's blocks lie one after another; places in the cache for all of them |
| a 9P message | 8168 bytes of data | nothing, if `diskfs` reads ahead by itself |

**Three sizes of step, each on top of the one before:**

1. *8192 bytes, within the limits of a call.* `PIECE` for the SD driver and the read of two blocks in `diskfs`. Small. For a file up to 8.4 MB/s in place of 6.4, a third more.
2. *16 KB or more, with read-ahead in `diskfs`.* Also `IOUNIT` for disks. `diskfs` must see that a file is read from one end to the other, or it reads for nothing; with one process, a client waits while it does. Up to 10 MB/s, half more than now.
3. *50 MHz.* By itself up to 8.7 MB/s, with step 2 up to 16.8. The card is asked with CMD6 whether it can, and is told to switch, and the controller is set for high speed. What it needs is in `reference/sd-high-speed.md`: no tuning, delay or drive strength in the standard's registers on either board, but two registers of the Pi 5 outside the standard, which must be read on the board first. It must stay at 25 MHz for a card that can't, and go back to it for one that says it can and then gives errors, by a new start of the card. That is decided at boot, by reading the same blocks at both speeds. QEMU can show the order of the steps, and only the board whether it works.

**Writes gain nothing from the first two.** `diskfs` writes one block at a time so that a loss of power leaves the old or the new, and a save writes blocks that aren't neighbours. The card's time to program, about 4 ms, is what counts there; steps 2 and 3 of this plan are what lowers their number.

**Recommended:** none before the board's figures for step 1. If `ed` starts in under 0.1 s and a save takes under 0.2 s, both aims are met, and what is left is the reading of large files. For that 50 MHz comes first: it gains as much as 8 KB requests do, it helps every program that reads the disk, and it changes only the driver.

## How it is checked

- The host tests of `lib/diskfs` cut the power between any two writes and in one. They run without the cache. In its place a test makes the same changes with it and without, up to a write that fails; the disk gets the same writes in the same order, so the cuts are the same. It also repairs what that leaves, but few of its rounds leave more than one thing to repair. Step 2 adds the replacement: old or new, whole, under its name, after each cut.
- `spike/power-check.sh`, with more cuts than usual. It gets a program that looks for the file all the time, and never may miss it.
- The counts above again, with the same script, which goes into the tree as `spike/reads-check.sh`. It counts and measures no time, so a busy host doesn't matter.
- On the board `cardspeed` and `powertest`, when a card is in.

Each step is merged by itself, the first one first. Decisions 120 (the cache), 121 (the rename), 122 (temporary files) and 123 (the access time) follow the answer.
