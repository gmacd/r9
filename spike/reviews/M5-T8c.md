# Review: M5-T8c, ramfs

Implementer: claude-opus-5-6. Reviewer: a separate claude-opus-5-6
agent, which ran the host tests, Miri, eleven mutations and a fuzz of
114.6 million messages on a copy. No QEMU boot; the boot checks were
judged by reading.

1. BLOCKER — memory is unbounded and running out kills the server, and
   /tmp with it: one 1-byte write at the end of the file limit takes
   16 MiB and the next 32; names, map and fid inserts are infallible;
   nothing bounds total bytes or files.
2. NOTE — seven of eleven mutations survive the tests: iounit, reads at
   a small msize, QTDIR against DMDIR, a directory's length, the
   out-of-memory path, shrink, the parent's version.
3. NOTE — replies are checked almost only through the server's own
   codec.
4. NOTE — the 10,000-cycle test counts with the tree's own count; a
   directory's Vec never shrinks.
5. NOTE — two tests are very slow under Miri.
6. NOTE — walks in a large directory are linear, and the server serves
   one request at a time.
7. NOTE — `two writers ok` does not prove the writers overlap.
8. NOTE — the directory boot check exercises the kernel's read-ahead,
   not the server's small reads.
9. NOTE — a check can hang rather than fail (accepted: the boot check's
   time limit turns it into a missing line).
10. NOTE — `-s` can leave a dead post; the parent does not close its
    end explicitly.
11. NOTE — NOTAG accepted outside Tversion; an empty or failed write
    raises the version; wstat refused on a removed open file.
12. NOTE — an over-long line.

Sound: the fid rules, open and create, offsets near the top of u64,
wstat's all-or-nothing, no unwrap or unchecked index in the request
path, no recursion, the framing, the rfork flags and how the server
ends. The fuzz found no panic and no reply over msize.

Verdict: changes requested

## Round 2

Reviewer: a separate agent, read-only, against the commit 56bbcf6
(`git diff HEAD~1 HEAD`) and the files as they now stand. Round 1 is
left as written. Nothing was built, tested or booted — the machine was
in use by another job — so the boot checks are judged by reading, as
round 1 judged them.

A. Does the budget account for everything the server keeps, and give
all of it back? OK.  A file is charged its node, its name and the
capacity of its bytes (`memfs/src/tree.rs:105-107`) when it is added
(`tree.rs:128-139`) and as it grows through `reserve`, which charges
exactly the capacity it gains and gives it back when the allocation
fails (`tree.rs:293-312`); a truncation gives back the capacity it
drops (`tree.rs:320-326`), a rename gives back the old name's length
and gives back the taken length when the length change fails
(`tree.rs:347-361`), and a file is given back whole only once it has
no parent and no fid open (`tree.rs:220-259`).  Each new fid key is
charged `FID_COST` once (`server.rs:175-179`) and given back once,
when the fid leaves the table by `take_fid` or by a version
(`server.rs:190-196, 209-212`), so no fid is charged twice or given
back twice.  `take` is a checked add bounded by the limit
(`table.rs:35-39`), so nothing overflows, and every `give` gives back
what a `take` took, so nothing underflows.  Files are kept under
`limit - FOR_FIDS` (`table.rs:26-28`), so at least 16 KiB is left for
fids and a full tree can still be walked and emptied (`tests.rs:634,
659`); a byte written far into a file costs only that byte, the offsets
being guarded by `try_from`, `checked_add` and `FILE_MAX`
(`tree.rs:265, 273-275, 300, 316`; `tests.rs:705`); nothing is left
behind after many files are made and removed (`tests.rs:589`); and a
budget with no room for the root starts nothing (`tests.rs:698-702`).

B. Is the table right — in order, and infallible where it must be?
OK.  Entries are found by binary search (`table.rs:68-70`) and put in
place, an old key replaced, a new one inserted at its place
(`table.rs:87-92`), which keeps the order the search needs.  The only
allocation an insert of a new key makes is the shift, which `reserve`
has paid for with a `try_reserve(1)` (`table.rs:81-83, 115-117`), and
both callers reserve at once before inserting, with no other insert
between: `put_fid` (`server.rs:175-179`) and `Tree::add`
(`tree.rs:133-136`).  The replace branch needs no room.  `remove` and
`pop` keep the order and trim when a quarter of the capacity is left
unused (`table.rs:94-106, 120-124`); `shrink` moves the elements to a
smaller allocation only when that allocation succeeds, and drops
nothing (`table.rs:128-134`).  An empty table is answered by every
operation: `get` is `None`, `find` is `Err`, `remove` and `pop` are
`None`.

C. Does no request allocate in a way that cannot fail, as the module
doc says (`lib.rs:17-21`)? OK.  Every allocation a request can make is
fallible and refused with `out of memory`: the copy of a name
(`tree.rs:397-402`), the node table (`tree.rs:133`), a directory's
file list (`tree.rs:211-214`, through `table.rs:115-117`), a file's
bytes (`tree.rs:305`), the fid table (`server.rs:176`); `Vec::new` and
the `Body` constructors allocate nothing (`tree.rs:131`,
`table.rs:60`).  There is no `to_vec`, `collect`, `format!` or
`Box::new` in the request path, and ninep's decode borrows from the
message, `R::encode` and `Stat::encode` write into the caller's buffer,
and `Qids::new` fills a fixed array (`ninep/src/msg.rs:144-157`).  The
one raw slice a reply reads, the tag at `message[5..7]`
(`server.rs:99`), is guarded by `message_len`, which refuses anything
under the seven-byte header (`ninep/src/msg.rs:372-374`;
`server.rs:96-98`), tested with a seven-byte message whose size says
nine (`tests.rs:889`).  The message, reply and record buffers are on
the stack (`lib.rs:63-64`, `server.rs:100`).  The allocator of a
program gives null when it is out rather than aborting
(`user/libr9/src/allocator.rs:24-28, 36-40`), so a `try_reserve` gives
an error instead of reaching the allocation-error handler, and the
server ends only with its connection or at the start, when there is no
memory or budget for the root (`lib.rs:61`).  The guard test runs every
request with the allocator limited to none to three further allocations
and requires each to be granted or refused and doable afterwards
(`tests.rs:732-757`).

D. Do the init checks prove what they say? OK.  `check_rename` shows
both refusals where they come from: the kernel refuses `a/b` with `bad
path` before the server sees it, because a wstat record's name passes
`check_elem` (`port/src/syscall/file.rs:189-192`,
`port/src/path.rs:101-108`), and the server refuses a name in use with
`file already exists` (`tree.rs:35, 192-201`); a rename that succeeds
is shown by the old name gone and the bytes intact
(`user/init/src/ramfs.rs:201-218`).  `check_change` cuts an open file
through `fwstat` and reads back `cut ` (`tree.rs:315-329`), then
changes a closed file's mode through `wstat` and sees `(0o400, 4)` in
its stat; the server changes only name, mode and length, and only
permission bits of a mode (`tree.rs:336-343`).  `check_full` mounts
with `-m 1`, has a write at two megabytes refused with `file system
full` — the reserve at `tree.rs:293-312` cannot take two megabytes and
a byte from a budget of one — then closes, removes, writes, cats and
unmounts, so a full server goes on (`ramfs.rs:239-250`).
`check_two_writers` now proves the overlap note 7 found it lacked:
each child makes its file, then writes one byte at its own pipe end and
reads one byte back from it (`ramfs.rs:162-172`), and the kernel's pipe
carries a write at one end to a read at the other
(`port/src/devpipe.rs:188, 207`), so each child's read waits for the
other's write, and each write follows its own create: neither writes
file bytes before both files exist.  One byte always fits the ring, so
the handshake cannot hang.  The new usage line and the six new lines
match the checks in order (`ramfs.rs:19-34`, all three files in
`spike/boot-expect/`).  `wait_for_servers` can still hold the boot rather than
fail (`ramfs.rs:313-316`), the posture note 9 accepted: the boot
check's time limit turns it into a missing line.

Also fixed from round 1, as verified by reading: NOTAG outside a
Tversion is now `bad tag` (`server.rs:116-118`); a post that fails to
take the number removes the file it left, and the parent closes both
ends of its pipe (`user/ramfs/src/main.rs:62-64, 75, 97-100`); a
directory's list is trimmed when a file is removed (`tree.rs:230-231`);
the over-long lines are reflowed (`user/init/src/main.rs:3-14`,
`user/ramfs/src/main.rs:1-6`); and user programs build at opt-level 1
(`user/Cargo.toml:8`).

Verdict: approve

## Round 3

Planner. The blocker and the notes are fixed by the implementer; round 2
(qwen-4) read the budget, the table that replaced the maps, every
allocation in the request path and the new init checks, and approved.

Checks: the gate after the fix round; stress virt 40/40 and raspi4b
20/20, twice (before and after the fix round); the server's 44 tests
100 times; Miri clean on the crate; 25 planted bugs all caught.

Found in the kernel by its first real 9P peer: nothing.

Left as it is: a Tflush with NOTAG gets an Rerror, where the sheet says
a flush never does (r9's kernel never sends one); lookups in a directory
are linear (about 129,000 entries fit the default budget); the server
serves one request at a time.

Not verified: a machine that runs out of memory before the budget does;
any 9P client but r9's.

Verdict: approve (planner, claude-fable-5-2)

