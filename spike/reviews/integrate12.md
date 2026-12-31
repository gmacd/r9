# Review of integrate12

**Verdict: can be merged, 2a3606b8 included.** I found no blocker: neither side lost anything in the merges, and the parts work together in the runs I made. There is one small fault in a test tool and a few stale texts.

## Findings, worst first

1. **`selftest storm` leaves the kernel keeping no crashed programs** (tried). `user/selftest/src/storm.rs:281` sets `/proc/broken` to 1 and `:327` sets it to 0, not to what it was.
   - From a shell in QEMU, `/proc/broken` said 4 before `selftest storm 12` and 0 after it.
   - Until somebody writes 4 back or restarts, a program that faults is not kept, so `stack` and `db` have nothing to look at. No boot runs `storm`, but it is meant for the board.
   - Mend: read the value first and write it back, as `broken::stress` does.
2. **A lock file made with `OEXCL` stays when its program is ended** (tried). In 60 rounds the file stayed 32 times in `/tmp`, 23 times on `diskfs`, 18 times in `/srv` and 8 times in `#g`.
   - Any create does this, so it isn't a fault of the join. But the text at `OEXCL` in `lib/syscalls.rs` names only a lack of memory or of a descriptor. Since M18-T5 one thread's fault ends the thread that holds the lock too.
   - With `ORCLOSE` the file never stayed (0 of 60, on `diskfs`). A sentence at `OEXCL` that says so would help.
3. **Texts that don't fit the joined tree** (read):
   - `spike/reference/9p.md:61`: M20-T5 and T7 "are to end" gaps 1 and 2 on `spike/integrate11`. They are in this tree. Line 272, "No program gives the server a list of groups yet (M20-T7)", is out of date for the same reason. Line 100 is too, for `diskfs`. The page does say that its tables are as of 89ade2d.
   - `spike/milestones/M18.md:70`: "there is no section 2 of the manual". There is one now, with `exits`.
   - `spike/decisions.md`, decision 100 (the host's owner takes a name in `/srv` and `#g`) doesn't say that `OEXCL` is the exception. Only `9p.md` and the code do.

## What holds

**The merges** (read, and lines compared by a script)
- For each file that both sides changed, I compared the lines that each side added or removed with the joined file. Only the reflowed `pub use` list in `libr9` and the older S-123 row differ. All names of both sides are in that list.
- `port/src/devproc.rs`, `port/src/proc/mod.rs` and `lib/syscalls.rs` were merged without a conflict and have both sides whole.

**The parts together** (tried, in QEMU on `virt`, at 9d210b71)
- I wrote a test in which threads make, write (empty writes too), open and remove files while the program ends by `exitsall`, a kill or a fault. It uses `ramfs`, `diskfs`, `/srv` and `#g`, with `OEXCL`, `OEXCL` with `ORCLOSE`, and files for exclusive use. Meanwhile `ann` makes the names in `/srv` and `#g` that the host's owner takes over.
- In 60 rounds, 20 for each way to end:
  - the reason was right each time, and no thread was left;
  - files for exclusive use opened again at once, so no fid was held;
  - each name could be made again with `OEXCL`, and a second create was refused;
  - both servers went on answering.
- At `halt` the kernel said `all memory was given back`. `selftest storm 12` passed in the same boot, but `virt` has no disks, so it did no disk reads.

**By reading**
- A request that is cut off by the end of all is flushed. Either its reply came first and counts, or the server never did it and the fid of a create is clunked.
- `put_made` decides in one hold of the table, also with `OEXCL`.
- Threads can't have different users: `become_user` refuses while memory is shared, and a child has the user and the `is_closed` mark of its parent. So the kill of all gives nobody a new right.

**Lists**
- The call table has 32 entries, with `exitsall` in it and in its test. `ratrace` and its tests know the call.
- The new checks print no line of their own in a boot that goes well, so `spike/boot-expect` needs no change. S-97, S-98, S-122 and S-123 agree with the README.

## The two later commits, `git diff 9d210b71 2a3606b8`

**No test checks less** (read, each hunk). There are 2786 `#[test]` and 11318 lines with an assert, both before and after.
- **Four asserts became `const` ones:** `kstack.rs` (2), `uartmini.rs` and `segment.rs`. They have only constants in them and stand in plain functions, so a false one now stops the build of the tests.
- **Changed loops and expressions give the same:**
  - `as_chunks_mut` in `elf.rs`: the table is an exact multiple of the entry.
  - `chain(before).rev()` in `sought.rs`: the same order.
  - `0..=2` and the brackets in `hard.rs`: `*` binds tighter than `|` anyway.
  - `1..b' '`, `*b"?s"`, `next()` for `nth(0)`, `then_some` in `winfs`, and the `-append` assert in xtask.
- The rest is type names, borrows, removed `clone()`s of values that are `Copy`, and `expect_err`.

**What xtask looks at** (tried: `cargo xtask clippy` for all three architectures passes with no warning)
- Each run now looks at every crate of the root workspace but the three architecture crates, with `--all-targets` for the host. Then it looks at the tests of its own architecture's crate, for `<arch>-unknown-linux-gnu`. So all three runs together cover all tests.
- One run alone doesn't cover the other two architecture crates. The gate and the CI run all three.
- `port` and the libraries are linted with their tests only for the host, not once for each architecture. Nothing is missed today, as no test there depends on the architecture.
- The `user/` workspace is linted as before, without tests. It has none.
- The new step needs the three `linux-gnu` targets. `rust-toolchain.toml` lists them.

**Outside the tests** only xtask's clippy step changed. In `riscv64`, `sbi::shutdown` is now left out of test builds, and the loop with `spin_loop` is only in test builds. The kernel itself is the same.

## Not checked
- I didn't run the host tests, `virt-selftest`, `virt-typed`, `virt-8g` or `raspi4b`, as the full checks run elsewhere.
- Nothing was run on the board. I made no joint run with a real or virtio disk: `diskfs` was on a file in `/tmp`.
- `acme` and `wsys` as servers while a program with threads ends: only read, in part.
- I didn't judge the figures in `page-allocator-measured.md`.

My worktree is removed. The joint test and its log are kept in `/home/dev/code/r9/integrate12/target/scratch/review/`, as `joint.rs` and `joint.log`. To run the test, add `mod joint;` and a line `Some(joint::JOINT) => return joint::check(libr9::args().nth(2)),` to `user/selftest/src/main.rs`.

## What was done (by the author)

- 1: the storm writes back the limit that it found.
- 2: said at `OEXCL`.
- 3: the texts are mended, and decision 100 has the exception.
