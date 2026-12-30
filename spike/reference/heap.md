# The heap of a program

For S-81. Read on 2026-12-30: the comments and the search of `sys/src/libc/port/pool.c` and `pool(2)` in Plan 9; for two-level segregated fit (TLSF; Masmano, Ripoll,
Crespo, Real, 2004 and 2008) only abstracts and descriptions, not the papers.

## What others do

- **Plan 9's pool**: arenas from `sbrk`, each filled by blocks with their size at both ends, so that a freed block finds its neighbours without a walk and joins them. The free
  blocks are in a binary tree by size, with a list of those of one size at each node. A search takes the smallest that fits. The tree isn't balanced: many different
  sizes in order make it as deep as they are many.
- **TLSF**: lists of free blocks by size, by powers of two and each of these cut into equal parts. Bitmaps say which lists hold any, so one or two instructions find the next
  list with a block, whatever the number of blocks. It takes a block that is good and not the best. The authors find fragmentation like best fit's.

## What r9 does

One heap for a program with one thread, over `sbrk`, in `lib/heap`.

- A block starts with 16 bytes: its size with a bit for free, and the size of the block before it, 0 for the first. So both neighbours are found at once.
- A free block has the next and the one before in its list after that, which is why a block has at least 32 bytes.
- 75 lists: one for each size below 512 bytes, then four for each doubling, and one for all from 1 MiB on. A word of 128 bits says which hold any.
- A request looks at the first 16 blocks of its own list, as there may be smaller ones in it. Then it takes the first of the next list that holds any: all there are large
  enough. The rest of the block goes back as a free one.
- If there is none, it asks the kernel. If the kernel refuses, it looks through all of its own list, since a block deep in there may do.
- The list from 1 MiB on is always looked through: there are at most as many as the program has MiB.
- So no call takes longer with more blocks, but for a program that is out of memory.

As before: the end is a block that is only a header; memory that follows on joins the last free block; a break that the program moved itself is stepped over; `realloc` stays in place
if the block after it is free and large enough; the kernel is asked for 64 KiB at least, and gets nothing back.
An alignment over 16 takes 16 bytes more than before, as the place of its block's address is no longer in the header.
