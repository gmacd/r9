# The page allocator, measured

M25-T1. The allocator is one bit for each page of 4 KiB (`port/src/bitmapalloc.rs`) and a byte for each page that counts the spaces which share it, both under one lock with interrupts off (`aarch64/src/pagealloc.rs`).

**How.** The code is on the branch `spike/m25-t1`, which isn't to be merged; the kernel there prints all lines at boot. QEMU, virt, 4 CPUs, 8 GiB, in three boots on 2026-12-31, each under the gate lock. Another session's machine may have run beside it. Growth and faults were measured in the last boot only. **The board is still to come**, and emulated times say little about it: compare them with each other. Two looks at the clock cost about 75 ns with the lock held, and four about 310 ns with the wait. Both are in all numbers, so short ones are really shorter.

## One operation

| Memory | A page, held | At most | A free, held |
|---|---|---|---|
| Nearly empty | 0.2 us | 0.06 ms | 0.17 us |
| The last 4 MiB of 8 GiB are free | 1.4 to 1.5 us | 2.5 ms | 0.17 us |
| One page of 512 is free | 0.5 to 0.6 us | 0.02 ms | 0.2 us |
| Every other page is free | 0.2 us | 0.02 ms | 0.16 us |

These are with one CPU, for 64 pages taken and then freed, over and over. The rare long ones go through all the bits: about 1.2 ms for 8 GiB, with two free pages far apart. With 4 CPUs that do nothing else, the lock is held up to 1.7 times as long and a page takes 2.3 us with the wait, against 0.45 us.

| A run of pages | Held |
|---|---|
| Nearly empty | 0.10 to 0.23 ms, as it begins at the start of memory each time |
| Nearly full, or no run that is long enough | **32 to 48 ms**, with interrupts off |

It looks at one page after the other. By reading, only drivers ask for runs, as they start; no program can cause one.

## What share it has

`held` is the lock's time and `with the wait` that of all CPUs together, so with 4 at once it is to be compared with 4 times the elapsed time.

| 64 MiB each | One: elapsed, held, with the wait | Four at once |
|---|---|---|
| Growth by `brk`, and the end | 107, 10, 24 ms | 414, 142, 558 ms |
| 5 forks | 845, 42, 138 ms | 2858, 898, 5483 ms |
| 5 forks, and the child writes to each page | 1622, 110, 328 ms | 6402, 1888, 8977 ms |
| 40 times a fork, an exec and an end | 547, 31, 84 ms | 1950, 553, 2441 ms |

- A write to a shared page takes 10 us, with one page taken and one or two counts looked at. Four programs at once: 30 to 55 us.
- A program's memory is there once `brk` returns, so a first write is no fault.
- The boot takes 5.4 s and holds the lock for 0.38 to 0.40 s in all, over 0.79 million operations.

## What this says

1. **The bitmap isn't slow for single pages.** Alone, the allocator holds its lock for 5 to 9 % of the time. A better search can win little there.
2. **The lock is what costs with several CPUs.** Four forks at once take 3.5 to 4 times as long as one, so they gain nearly nothing from 4 CPUs, and about half of all CPU time goes to waiting for this lock and holding it. A fork takes it once for each page to count it, and once more when the page is given up. No other way of finding free pages changes that. Taking the lock once for a table of 512 pages would, or counts that need no lock.
3. **A run is slow when there is none,** 32 ms and more with interrupts off, which misses ticks. A look at a byte or word at a time, or a summary, mends it.
4. **Nearly full memory** has holds of 1 to 3 ms. A summary above the bits, or a list of free pages, mends that.

So T2 should compare the candidates with point 2 in mind: what matters is how often the lock is taken, more than how a page is found.

Not measured: the board, more than 8 GiB, how much of the wait is an effect of the emulator, and memory that a long use has broken into pieces, as the patterns here were made.
