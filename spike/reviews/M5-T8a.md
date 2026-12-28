# Review: M5-T8a, a heap for libr9 and the mount command

Implementer: qwen-4. Reviewer: claude-opus-5-6, which ran the heap's
tests, Miri and its own fuzz on a copy. With `sbrk` returning aligned,
contiguous memory it found no sequence that overlaps blocks, corrupts
the heap or returns a misaligned pointer.

1. BLOCKER — the heap's tests never run in the gate: libr9 is in the
   `user/` workspace, which `cargo xtask test` does not test.
2. BLOCKER — a program's own `sbrk` breaks the heap: after one, every
   growth is refused and leaks 64 KiB; an unaligned one before the
   first allocation misplaces every header.
3. BLOCKER — growing in place takes the whole next free block and
   never splits: 100 small `Vec` growths took 6.5 MiB for 12.8 KiB
   live.
4. BLOCKER — the random test checks the allocator's own headers after
   each step, and overlap and contents only at the end.
5. BLOCKER — `mount` accepts extra arguments.
6. NOTE — Miri rejects the test harness (a read-only borrow written
   through; unaligned backing memory); the allocator is clean once
   those are fixed.
7. NOTE — join orders, contents after realloc, refusal points and the
   overflow case are missing or weak in the tests.
8. NOTE — init's heap check makes one 1 MiB allocation, grows nothing,
   would not see an overlap, and leaves init holding 1 MiB that every
   later fork copies.
9. NOTE — growth asks for more than it needs when the last block is
   free.
10. NOTE — every allocation carries alignment padding it does not
    need.
11. NOTE — no SAFETY comment on the `GlobalAlloc` impl; safe functions
    that dereference any integer.
12. NOTE — an inline comment; `size == 0` exits that hide corruption; a
    missing newline.
13. NOTE — the aname pair is a tuple, whose layout Rust does not fix.

Verdict: changes requested

## Round 2

Reviewer: qwen-4, read-only. The allocator was rewritten into a
top-level `heap/` crate (core, first-fit, over `grow`) with a thin
`GlobalAlloc` wrapper in `user/libr9/src/allocator.rs`, and the tests
were rewritten around a fake `Kernel` with patterned contents and
per-step checks. All five of round 1's blockers are addressed: the
heap's tests now run in the gate (`--package heap` in
`xtask/src/main.rs:1009`, plain and under Miri; the crate is a
workspace member, so workspace clippy lints it, and `build_user`
compiles it through libr9 with `build-std=core,alloc`); a program's
own `sbrk` is stepped over by `extend` (refuse below `top`, join when
contiguous, span the gap with the old fence as a live block);
in-place growth splits and frees the rest; the random test checks
overlap, alignment and contents after every step; and `mount` refuses
a fourth operand. The four questions:

A. Block layout and arithmetic — OK. A block is a 16-byte header
   whose first word is `size | FREE`, blocks start at multiples of 16
   and sizes are multiples of 16, the heap ends in a live 16-byte
   fence (`heap/src/lib.rs:26-39`, `:193-195`). `split` keeps a rest
   under `MIN_BLOCK` in the live block and joins a bigger rest with a
   free next block (`:145-159`); a rest is always 16-aligned because
   `bytes` and `size` are multiples of 16 — in `realloc`,
   `ptr.addr() - block.at` is too, since the payload address is a
   multiple of `align.max(16)` and the block start one of 16.
   `dealloc` joins a free next block and a free block before
   (`:251-267`). An over-aligned allocation lies at
   `align_up(block.at + 16, align)` with the block address in the word
   before it (`:217-222`, `:231-242`); the padding it reserves,
   `HEADER + align - ALIGN` (`:207`), is exactly enough, since
   `addr - at <= align`, so `addr + payload <= at + bytes`. The gap
   case: heap end `0x21000` (`top` the same), the program sbrks to
   `0x21010`, `grow` returns `0x21010` — the old fence at `0x20ff0`
   is stored as a *live* block of `at - fence = 32` bytes spanning
   `[0x20ff0, 0x21010)`, covering the fence, the program's memory and
   any pad, so none of it is ever given out, and the new free block
   starts at `at = 0x21010` (`:184-188`). With a `grow` address that
   is not a multiple of 16, `at = align_up(from, 16)` keeps every
   header 16-aligned and every size a multiple of 16. Growth with a
   free last block asks only for `bytes - last.size` (`:168-172`),
   at least `STEP`. `realloc` stays in place when the block plus a
   free next block reach `bytes` and splits, leaving the rest free
   (`:296-300`); otherwise it allocates, copies `min` bytes and frees
   (`:302-309`); a shrink returns its tail through the same `split`.
   Every addition and rounding that can overflow is checked:
   `align_up` via `checked_next_multiple_of` (`:64-66`),
   `payload_size` (`:69-71`), `alloc`'s total (`:207`), `extend`'s
   `missing`, `top` and `at` (`:170`, `:175`, `:177`), `realloc`'s
   (`:287`); a request near `usize::MAX` returns null before any
   store. `count >= STEP` in every `extend` also keeps
   `end - HEADER - at` from underflowing (at least 65490).

B. Unsafe code — OK. Every unsafe block in `heap/src/lib.rs` and
   `user/libr9/src/allocator.rs` carries a SAFETY comment, and each
   states what is true: the reads in `blocks` rely on blocks tiling
   `[start, end)`, which the heap maintains; the writes in `extend`
   land in new, fenced or freed memory; the GlobalAlloc impl's
   single-threaded assumption is said in the doc and in the SAFETY
   comment, as the brief asks (`allocator.rs:13-22`). No safe
   function lets a caller cause UB: the only integer dereferences are
   inside unsafe fns whose contracts the safe callers uphold, and
   `Heap::new` is a `const unsafe fn` used in the static initializer
   with the pure fn pointer `grow` (`allocator.rs:48`). The one weak
   spot is finding 2 below.

C. The GlobalAlloc impl — OK. Zero-size layouts never reach it (the
   trait contract forbids them) and the heap would serve them anyway
   (`payload_size` uses `max(size, 1)`). `alloc_zeroed` is the
   default — `alloc` then `write_bytes`, sound on fresh memory.
   `realloc` refuses via `Layout::from_size_align(new_size,
   align).ok()?` (`heap/src/lib.rs:284`) what the trait contract says
   callers must not send — a `new_size` whose rounding overflows
   `isize` — and the checked `payload_size` catches the rest. A grow
   that fails leaves the heap untouched: `grow` is the first thing
   `extend` does (`:174`) and every store follows it, `alloc` returns
   null, and the test `a_refusal_leaves_the_heap_usable` checks the
   heap stays usable and grows again afterwards. Nothing allocates on
   the OOM path: `out_of_memory` calls `exits`, a syscall; `fail` and
   `eprintln` write from fixed stack buffers; the heap itself never
   panics on a request.

D. The mount wrapper and command — OK. The wrapper
   (`user/libr9/src/syscall.rs:640-666`) passes fd in x0, afd in x1,
   the old path's address in x2 and length in x3, the flag in x4, and
   the address of the `[u64; 2]` pair `{ptr, len}` in x5, null for no
   name — the same order as the kernel's `mount_on([fd, afd, old,
   oldlen, flag, aname])` (`port/src/syscall/file.rs:209`) and its
   `copy_name`, which reads the pair as a little-endian (ptr, len)
   (`:224-235`); the kernel's own tests use the same convention
   (`port/src/syscall/tests/mount.rs:41`). `afd` is `u64::MAX`, which
   the kernel requires (`file.rs:210-212`) and the command passes
   (`user/mount/src/main.rs:35`). A fourth operand fails the
   `(Some, Some, Some, None)` destructure and gives usage
   (`main.rs:26-30`); `-a` with `-b` gives usage after it
   (`main.rs:31-33`); the command is shaped like `user/bind`, errors
   go out as `mount: <errstr>` with that exit status, and init checks
   the three usage cases and `/dev/null` against the kernel's
   `cannot mount that file` (`user/init/src/main.rs`,
   `check_mount_command`).

Findings:

1. NOTE — the allocator is not where the brief puts it. The brief
   (`spike/milestones/M5.md:1052`) says a new `user/libr9/src/heap.rs`;
   the code is a top-level `heap/` crate with the wrapper in
   `user/libr9/src/allocator.rs`. The deviation is defensible — the
   brief's own host-test requirement is hard to meet inside the
   no-std `user/` workspace, which `cargo xtask test` does not test,
   and the split is what puts the tests in the gate — but it should
   be acknowledged, and the brief updated if it stands.
2. NOTE — `split`'s contract is weaker than its proof. Its `# Safety`
   says the `size` bytes at `at` are "one or more whole blocks"
   (`heap/src/lib.rs:140-144`), but the call-site justification for
   reading the next block, "the bytes end before the last fence, so a
   block follows them" (`:151-152`), holds only because `size` never
   covers the fence. Both callers pass a block that cannot include
   the fence (a free block, or it plus a free next block), so nothing
   is wrong today, but a future caller passing the fence within
   `size` would read past the heap's end. Say in the contract that
   the fence is not among the blocks, or that a block follows `at +
   size`.

Verdict: approve

## Round 3

Planner. The round 1 reviewer (claude-opus-5-6) fixed all thirteen
findings and in doing so rewrote the allocator as the `heap` crate, so
that the gate runs its tests; round 2 (qwen-4) read the new code line by
line and approved, with two notes: the crate is not where the brief put
it (accepted: it is what puts the tests in the gate), and `split`'s
contract did not say the fence is excluded (fixed).

Evidence: nine of the fourteen new tests fail on the first allocator;
seven planted bugs in the new one are all caught by the random test;
Miri is clean on the crate; 100 runs of its tests pass.

Not verified: the out-of-memory exit on a booted kernel; a successful
mount (waits for the ramfs server); `cargo xtask test --miri` did not get
past a mount device test in five minutes, cause unknown.

Verdict: approve (planner, claude-fable-5-2)

