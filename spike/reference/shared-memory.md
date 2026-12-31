# Processes that share memory: a review for M18

Written on 2026-12-30 for `milestones/M18.md`, from manuals, papers, specifications and design documents, in our own
words. No source code of a kernel or another project was opened for it. Later that day the parts about Plan 9 were checked
against the trees of Plan 9 and 9front, their sources too. **Unverified** marks what is from memory or was
not found in a source, **corrected** what was wrong or open before the check. File and line numbers are of `plan-m17` at 5977378.

In short:

- Processes in one memory share **all** of it, stacks too. Plan 9's private stack at one address doesn't go with Rust.
- `rfork` with `RFMEM` gets an entry address, a stack size and an argument. The kernel makes the stack and frees it.
- The kernel has one way to wait: sleep while a 32-bit word has a value, and wake those who sleep on it. Plan 9's
  semaphores and `rendezvous` are library functions over that.
- One that calls `exits` ends alone. A fault, a kill or an unhandled note ends all of them.
- Most of the work is in the kernel: a page fault that is harmless today would kill a neighbour, and an unmap by a
  neighbour in the middle of a kernel copy would panic.

## Checked against Plan 9 and 9front, 2026-12-30

- **Nothing found speaks against the five decisions.** Two are confirmed from an unexpected side. When memory runs out, both kernels kill
  **all** that share the heap of the one they chose. And the private stack at one address is what Plan 9's C library builds its data for each process on, so it is a
  convenience for C, not something that sharing needs.
- **`RFMEM` is 1 << 5** in both, as assumed.
- **Changed, 7.2 and T6:** a waiter that a wake has taken off its sleep returns 0 even if the deadline has passed too. Plan 9's semaphore with a limit needs the same rule, and passes the wake on instead.
- **Changed, 7.3 and T5:** Broken processes (M17) are written into the ends: the end of all leaves one Broken process, the one that faulted, and it keeps the space.
- **Changed, T2:** `Space` is counted, so `/proc/<pid>/mem` of M17 can hold a reference while it copies. 9front reads memory that way.
- **Noted, 7.4:** Plan 9 refuses to shrink a heap that is shared, since a neighbour may be in a system call with an address in it. We allow it, because copies may fault after T1. If T1 fails or is late, refuse it too.

Files read, in both trees unless noted. `sys/man/2`: brk, exec, exits, fork, ioproc, lock, notify, rendezvous, segattach, semacquire, thread; of brk, exec, lock, notify and thread only parts, and ioproc only where the two differ. `sys/doc`: 9.ms, in
parts. `sys/src/9/port`: proc.c, sysproc.c, segment.c, in parts; in 9front also fault.c. `sys/include/libc.h` for the flags. 9front only: `sys/src/9/arm64/mmu.c`, `sys/src/libthread/note.c`,
`sys/src/libc/9sys/callmain.c`.

## 1. Plan 9 and 9front

**rfork(2)** <https://9p.io/magic/man2html/2/fork>
- `RFMEM` shares data and bss, and goes only with `RFPROC`. Stack segments are not affected. Its value is 1 << 5.
- What is shared is each segment, not the space (source). Each process has its own list of them, so a `segattach` or `segdetach` by one is **not seen** by
  the others, while growth of the heap is. In r9 all is shared, attached memory too.
- 9front: `RFNOMNT` also closes all `#` devices but those for pipes, descriptors, the environment, the console and processes. A fork fails when there is no process slot, where Plan 9 waits.

**What happens to those who share** (source, as the manuals don't say)
- `exits`: the one ends and gives up its references. The others go on. `atexit` functions run only in the process that registered them (exits(2)).
- `exec`: the one gets new segments and the others keep the old ones. Attached memory goes along, unless it is marked to be left.
- A fault, or a note that nobody handles: only the one ends, or stays Broken with its references. The others go on, and may wait for ever for a lock it held.
- No memory: the kernel picks the largest process and kills it **and all that share its heap**.
- `brk`: growth is seen by all. A shrink fails with an error while the segment is shared.
- A plain fork copies each segment under its lock, one after another, so the copy isn't of one instant there either.

**TLBs** (source)
- Before a page is given back, its entries are cleared, all processes with that segment are marked, and the kernel **waits** until each CPU that runs one has switched or
  taken a clock tick, and so flushed. Only then the page is freed. The same is done after a fork has made shared pages copy-on-write.
- 9front also starts a page fault again if a flush came while it was being resolved, since the entry it made may be old.
- On arm64 each process has its own tables and ASID, so a broadcast for one doesn't reach its neighbours; hence the marks. r9 has one table for a space, and a broadcast is enough.

**The paper** <https://9p.io/sys/doc/9.html>
- One kind of process; what is shared is chosen bit by bit. The stack is always copied on write.
- A program that must not block makes a helper process for the slow read.
- All synchronisation is built on `rendezvous`; spin locks are in a library.

**rendezvous(2)** <https://9p.io/magic/man2html/2/rendezvous>
- The first of two with one tag sleeps; the second wakes it and they exchange a value. Interrupted, it gives `~0`.
- Tags belong to a group, which a fork shares unless it has `RFREND`.

**semacquire(2)** <https://9p.io/magic/man2html/2/semacquire>
- `semacquire(addr, block)` waits until the integer is positive and takes 1. It gives 1, 0 (not to be had, and not to
  block) or -1 (interrupted). `tsemacquire(addr, ms)` waits that long at most. `semrelease(addr, count)` adds, never
  blocks, and gives the new value. The memory may be shared by `RFMEM` or by `segattach`.
- The sleepers are kept with the segment and found by their virtual address (source). So two programs that attached one segment at different addresses don't meet; with our key they do.
- One that is woken but leaves for a note or a timeout wakes the next in its place (source).

***Semaphores in Plan 9***, Mullender and Cox <https://swtch.com/semaphore.pdf>
- Reason: a real-time process must wake another without a risk of blocking, which `rendezvous` can't promise.
- Without contention user code needs no system call: a count in user memory, and the kernel's semaphore only below 0.
- A lock is two words, `key` (how many want it) and `sem`. All zero is unlocked.
- The kernel may not touch user memory under a spin lock there, since that can fault for long. So the waiter is queued
  first and then tries. Spin, a model checker, found a lost wakeup in that: a release can wake one who no longer needs
  it, while another sleeps. Each acquirer therefore wakes one more as it leaves.
- With 1000 processes, spin locks took 18 to 44 µs per operation on several CPUs, semaphore locks 2.5 to 5.6. Spinning
  before the sleep gained nothing measurable.

**Sleep and wakeup** <https://9p.io/sys/doc/sleep.html>
- Looking for a sleeper before taking the lock lost wakeups, for months unseen. The condition must be tested again after
  a sleep. The authors want automatic checks of such code, not only tests.

**lock(2)** <https://9p.io/magic/man2html/2/lock>
- Spin locks are discouraged. After failures `lock` sleeps: a thousand times 0 ms, then a thousand times 100 ms, then a second each.
- `rsleep` gives up its `QLock` and sleeps in one step. A fork with a lock held in shared memory is an error.

**thread(2)**, **ioproc(2)** <https://9p.io/magic/man2html/2/thread> <https://9p.io/magic/man2html/2/ioproc>
- Procs are processes made with `RFPROC`, `RFMEM` and `RFNOWAIT`. Threads are coroutines in one proc and switch only when they wait.
- Thread stacks are in shared memory, so pointers to variables on them are good in every proc.
- Channels carry messages of one size, with or without a buffer. `alt` waits for one of several.
- A blocking system call stops all threads of its proc, so an `ioproc` makes it in a proc of its own.
- `threadexits` ends a thread, `threadexitsall` the program. `procexec` replaces one proc, which has only one thread.

**notify(2)** <https://9p.io/magic/man2html/2/notify>
- The handler belongs to a process, and a fork keeps it. A note is for one process, also among those who share memory (source).
- **exec(2)**: data private to each process is at one address, since each has its own stack there. r9 has `TPIDR_EL0` for it.

**9front**: the calls are the same, with the same meaning. **Corrected**: this was all unverified. rendezvous(2), semacquire(2) and segattach(2) have not changed by a word.

**Go on Plan 9** <https://go.dev/wiki/Plan9>
- It needs a kernel with `tsemacquire` and `nsec`: a runtime wants a wait with a limit and a monotonic clock. That each
  of its threads is an `RFMEM` process with a semaphore of its own is unverified: neither tree has Go, and no manual speaks of its needs.

## 2. QNX

- A process holds the memory, and threads are scheduled, by priority over all processes. A free mutex is taken by
  compare-and-swap; the kernel is entered only for contention.
  <https://www.qnx.com/developers/docs/6.5.0SP1.update/com.qnx.doc.neutrino_sys_arch/kernel.html>
- Whoever holds a mutex gets the priority of the highest waiter until it unlocks. Semaphores don't do this and always
  enter the kernel. Condition variables may wake falsely. (same page)
- The word names the owner. If the owner died, the next lock fails with `EOWNERDEAD`. A signal handler runs and the wait
  goes on. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.lib_ref/topic/s/syncmutexlock.html>
- In memory shared by processes that don't trust each other, a false owner in the word raises a stranger's priority. The
  cure is to enter the kernel each time.
  <https://www.qnx.com/developers/docs/7.0.0/com.qnx.doc.neutrino.sys_arch/topic/kernel_Sharing_sync.html>
- Messages: the sender is blocked until the reply, and priority goes along. If the server ends, the send fails.
  <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.sys_arch/topic/ipc_Sync_messaging.html>
- A fault in a thread ends the process if nobody handles the signal: unverified.

## 3. Linux

- `clone` with `CLONE_VM` shares memory, also later maps and unmaps; the caller must give a stack. `CLONE_SETTLS` sets
  the thread pointer. `CLONE_CHILD_CLEARTID` zeroes a word at the end and wakes a futex there, so that a library can free
  the stack. <https://man7.org/linux/man-pages/man2/clone.2.html>
- An `exec` by one thread destroys the others, and `exit_group` ends all.
  <https://man7.org/linux/man-pages/man2/execve.2.html> <https://man7.org/linux/man-pages/man2/exit_group.2.html>
- **futex**: compare the word and sleep, as one step against other operations on it. That closes the gap in which a wake
  is lost. Processes with the same physical memory meet at it, whatever its address.
  <https://man7.org/linux/man-pages/man2/futex.2.html>
- **futex2**: `futex_waitv` waits for one of up to 128 words. <https://docs.kernel.org/userspace-api/futex2.html>
- **Robust futexes**: a list in user memory of locks held, which the kernel walks when a thread dies, to mark them and wake
  one waiter. <https://www.kernel.org/doc/html/latest/locking/robust-futexes.html>
- **PI futexes**: the word has the owner's number and the kernel lends priority. (futex page)
- **rseq**: data for each CPU without atomics. <https://docs.kernel.org/userspace-api/rseq.html> **membarrier**: the rare
  side pays for the barrier of the frequent one. <https://man7.org/linux/man-pages/man2/membarrier.2.html>
- **io_uring** waits for a futex beside other I/O since 6.7: one wait for memory and files.
  <https://man7.org/linux/man-pages/man3/io_uring_prep_futex_wait.3.html>

## 4. Recent work

- **Fuchsia**: wait takes the value expected, an owner who may inherit priority, and an absolute deadline. The kernel never
  writes the word. It makes no spurious wakeups itself, but callers must expect them: an unlock may wake an address that
  was freed and used again. <https://fuchsia.dev/reference/syscalls/futex_wait>
  <https://fuchsia.dev/fuchsia-src/reference/kernel_objects/futex>
- **WebAssembly**: wait gives 0 woken, 1 not equal, 2 timed out; notify gives how many it woke.
  <https://github.com/WebAssembly/threads/blob/main/proposals/threads/Overview.md>
- **Structured concurrency**: whoever starts tasks doesn't return before all have ended, and gets their errors.
  <https://vorpus.org/blog/notes-on-structured-concurrency-or-go-statement-considered-harmful/>
- **Rust's scoped threads** are that: threads borrow from the caller's stack, and `scope` joins them all.
  <https://doc.rust-lang.org/std/thread/fn.scope.html>
- **Embassy**: tasks without a heap, an executor that sleeps when nothing is ready, a wake that polls one task. A task that
  blocks stops the rest. <https://embassy.dev/book/>

**What Rust needs from an OS**
- `Send` and `Sync` say that a value or a reference may go to another thread.
  <https://doc.rust-lang.org/nomicon/send-and-sync.html> So one address must mean one memory in all threads. A private
  stack breaks that **in safe code**: `scope` lends references to the stack.
- Atomics follow C++20; plain accesses that race are undefined. Atomics of different sizes on one place must not
  race either. <https://doc.rust-lang.org/core/sync/atomic/index.html>
- `std` wants threads with a stack size, join, yield, sleep, thread-locals, a clock and a futex or the like (the list is
  unverified). Thread-locals may be built any way that works.
  <https://doc.rust-lang.org/std/thread/struct.LocalKey.html>

## 5. aarch64

- A TLB entry that isn't global has an ASID. `TLBI ...IS` goes to all cores of the inner shareable domain, and `DSB ISH`
  waits for them, so no core has to be interrupted. ASIDs may differ between cores; the CnP bit (Armv8.2) promises that
  they don't. To move a page: invalid entry, `DSB`, `TLBI`, `DSB`, new entry. In between an access faults.
  <https://documentation-service.arm.com/static/68e680a2587fd957f5efd742>
- r9 has no ASIDs: all user pages are of ASID 0, each CPU flushes its TLB when it loads another root, and changes of an
  entry are broadcast already (`vm.rs:872`, `vm.rs:955`). **That is right for several CPUs in one space.** ASIDs would only
  make switches cheaper.
- `LDXR` with `WFE` doesn't lower contention, and a lone `WFE` may sleep for long.
  <https://developer.arm.com/community/arm-community-blogs/b/architectures-and-processors-blog/posts/multi-threaded-applications-arm>
- LSE atomics are optional in Armv8.0 and required from 8.1. The Pi's Cortex-A76 is Armv8.2 and has them (Arm's manual,
  from a search summary). QEMU runs as a Cortex-A72 (`xtask/src/main.rs:129`), which has not (unverified). So programs keep
  load/store exclusive, as they are built now.
- `TPIDR_EL0` is for programs and the kernel saves it with the registers (`trap.rs:128`, `trap.rs:148`).

## 6. What to take, and what to avoid

| Take | Why |
|---|---|
| Compare and sleep on a word (Linux, Fuchsia, Wasm) | The kernel only reads the word. Mutex, condition variable, semaphore, channel, timeouts and a later `std` all fit |
| The names and rules of semacquire(2) in the library | Parity for who writes programs, tested by loom and not in the kernel |
| An absolute deadline (Fuchsia) | An interrupted wait goes on without sums |
| Thread stacks in shared memory (thread(2)) | Rust needs it, and one page table is enough |
| `scope` and join as the usual way | No thread outlives what it borrows |
| `exec` of one leaves the others (Plan 9, confirmed) | A thread can start a command without a copy of the memory |

| Avoid | Why |
|---|---|
| A private stack at one address | Unsound with safe Rust, and needs a page table for each process |
| Semaphores that the kernel counts | It must write user memory in the wait; that is where the paper's race was; a timeout is harder |
| `rendezvous` as a system call | Both sides can block, and nothing on r9 needs it. As a function it is short |
| Priority inheritance, owners | r9 has no priorities. Look again if they come |
| Robust lists | If all die together no lock is left behind. Between spaces a server is the r9 way |
| rseq, membarrier, waits on many words, ASIDs | No need measured |
| Spinning, `WFE` in programs | No gain in the paper. Measure on the Pi first |
| Coroutines as in libthread | They save memory, but any blocking call stops them all. A thread is a process |

## 7. The recommended design

### 7.1 rfork with RFMEM

`rfork(flags, entry, stack_len, arg)`, with `flags` in x0 as now and the rest in x1 to x3. `RFMEM` is 1 << 5, Plan 9's
number. Without it the call is as today.

- Only with `RFPROC`. All other flags mean what they do now. The child is an ordinary process with a pid, its own error
  string, current directory, alarm and notes.
- The kernel maps `stack_len` bytes, rounded up to pages, from 16 KiB to 2 MiB, with an unmapped page below. They are
  zeroed and mapped at once, as all memory is.
- The child doesn't return from the call. It starts at `entry` with `arg` in x0 **and** in `TPIDR_EL0`, `sp` at the
  top of its stack, all else 0. So no note can come before its thread pointer is set.
- It has the caller's note handler and doesn't inherit a handler that is running.
- Errors: `bad flags`, `bad address` (the entry is no text), `bad argument` (the length), `interrupted`, out of memory, stacks or processes. Nothing is
  left then.
- A plain `rfork` by one of several copies the memory and makes a process that is alone in it. The copy is not of one
  instant, as the others run on.

### 7.2 Waiting

`waitword(addr, old, deadline)`: sleep if the `u32` at `addr` is `old`.
- 0: woken by `wakeword`, or for no reason. The caller always looks again.
- 1: the word was not `old`. 2: the deadline came, in nanoseconds of `nsec`; `u64::MAX` is never. One that has passed only
  tests. The clock ticks 120 times a second, so it can be about 8 ms late.
- -1: `interrupted`, or `bad address` if it isn't mapped or not a multiple of 4.

`wakeword(addr, count)`: wake up to `count` who sleep there, those who came first first. It gives how many. It never blocks,
never reads the word, and an address that isn't mapped wakes nobody. One that isn't a multiple of 4 is `bad address`.

As built (T6, `proc/words.rs`): numbers 32 and 33. A device's memory is `bad address` to wait at, since the word is read under a
spinning lock, and wakes nobody. A word that can only be read can be waited for.

**The key** is the space and the address, or for attached memory its segment and the offset, so that programs with one `#g`
segment meet. Not the physical page: a copy on write changes that.

**No wakeup is lost**, because:
1. The waiter reads the word, compares and marks itself asleep in one hold of `procs`. r9 may do so under a spinning lock,
   where Plan 9 could not, since user memory is always resident. If the read faults it lets go, resolves the fault and starts again.
2. The waker changes the word first and then takes `procs`. If its hold is first, the waiter's read sees the change. If the
   waiter's is first, the waker finds it asleep.
3. A process that a wake has taken off its sleep returns 0, also if a note is due or the deadline has passed by then. The note comes after the return.
   So a wake is never spent on one who reports `interrupted` or 2. `sleep.rs:134` has the same order.
4. A wake is lost with a process that is killed before it acts on it. In one space all die, so nobody waits for it. In a
   shared segment another program can hang, as with any lock there.

The sleepers are found by a walk of the process table, which has 128 slots. Without contention nobody enters the kernel, which
matters since `procs` is a busy lock (S-37).

### 7.3 Ends

| What happens to one | It | The others |
|---|---|---|
| `exits` | ends, and its stack is unmapped | go on |
| `exitsall(msg)`, new; `main` returns; a panic | ends | end, with the same status |
| fault, or no memory for a copy | ends | end, with its reason |
| `kill`, or a note that nobody handles | ends | end, with its reason |
| a note that it handles | runs its handler on its own stack | nothing |
| `exec` that succeeds | leaves with a new space; its old stack is unmapped | go on |
| `exec` that fails | goes on as before | nothing |

- **The first reason is that of all.** One that is marked ends with the reason of its mark, whatever it does itself meanwhile: a fault, an `exitsall("")`, an `exits`. So the parent hears of the first fault and not of what came of it. The same holds for a process that is alone: one that was killed, and faults or calls `exits` before the kill takes effect, ends as `killed`.
- **One that has left by `exits` is no member any more**, even while it still closes its files. A kill of it then is for it alone, and it ends with the reason that it gave.

- **Why all die**, unlike Plan 9 (except when memory runs out): the dead one may hold a lock, or have half changed the heap. Its stack may be lent to others,
  who would read freed memory. And the parent waits for the first process and must hear of the fault.
- The end of all: in one hold of `procs` each member is marked to die with the reason and woken. `rfork`
  looks for the mark in the hold that makes the child (`add_child` in `fork.rs`), so none is born after. The CPUs they run on are interrupted,
  or it takes until the next tick. One in a sleep that can't be interrupted ends later, and the memory stays until then.
- **Broken** (M17): the one that faulted first is kept with the memory, the text and all stacks, the others end. So it is one of the four, and its memory is what the fault left, but for what the others did until they ended. It isn't a member any more: what is attached goes with the last of the others, as the memory of a device may need a close, which may sleep, and freeing a Broken one must need nobody.
- **Notes** go to one process. A note to a group goes to each member, threads too. A thread stays in the group, so
  that ^C also reaches the commands it starts.
- Children belong to the process that forked them. When a thread ends, nobody can wait for its commands.
- A member that ends doesn't wait for one that copies the space or changes it, which then unmaps its stack. A copy of a large space stops within 1024 pages of a kill or a note. Then what is there of it is given back, which takes about as long as the copying had taken. The one that copied has to do that before it ends, but its neighbours don't wait for it. `brk`, an attach and the start of a member do wait for a copy: up to a second for 1 GiB in QEMU. A kill of the program ends that wait too, as it ends the copy; a note to the one that waits doesn't.
- `exec` closes the `OCEXEC` descriptors of a shared group for all (`syscall/exec.rs:159`), so whoever starts a command takes `RFFDG`.
- The first stack stays until the space goes: `args` points there.

### 7.4 The kernel

A new `Space`, held by `Arc` in each process: the `AddrSpace`, the segments, what is attached, the text, the thread stacks, how
many members still run, and the reason of the end. Two locks:
- `changing`, a `QLock`: one `brk`, attach, detach, stack or fork at a time.
- `space`, an `IrqLock` for the entries and the list. Inside it only `page_alloc` is taken. It is never taken inside `procs`.

Two counts, since two things end. The last **member** that leaves unmaps what is attached and the text, as a process, because that may
sleep. The last **reference** goes in `give_back`, after that CPU has unloaded the root, and only then `aspace_free` runs.

**T1 is done** (2026-12-30): `aarch64/src/usercopy.rs` and `umem.rs`. A write that faults takes the page and goes on; a read that faults gives `bad address`, until T3 has it look again.
`selftest cost`, in instructions, on `virt` with `cargo xtask qemu-args`, `-smp 1` and `-icount shift=0,sleep=off`, before and after (the levels depend on the machine's devices, the differences don't): a null call 588 and 587, a read of 8192 bytes 117,943 and 116,092, of one byte 3555 and 3531, a write of 8192 bytes
113,120 and 111,309, of one 2505 and 2505. The time on the Pi isn't measured.

**Two things are newer than this section.** Neither changes the design:
- S-101: an exec reads its arguments from the caller's memory while the new space is built, a piece at a time, with the caller's space loaded for each. Each pair is read once, so a neighbour that
  changes them gives the old or the new argument, or an error. T2 must have `load_own` load the space of the `Space`. The test build checks which space is loaded at each copy.
- S-93: a spin lock is offered to the next CPU in turn, but isn't kept for it. Nothing here counts on the order. `own_page` would hold the lock `space` while it copies a page, as it
  masks interrupts for that today.

**For T3**, from the review of T1: a neighbour's `own_page` has the entry invalid for a moment, so a **write** by the kernel can fault then too and get a false `bad address`, not only a read. `write_out` must
look again under `space`. Three plain copies in `aarch64/src/aspace.rs` don't go through the new routine: `arch_aspace_copy_in` (exec, into a space that nobody runs in), `arch_aspace_copy_out`
(`/proc/n/mem`) and `copy_page` in `own_page`. The last two need `space` as soon as a neighbour can unmap.

**For M20** (`users.md`): see the interface below, `is_alone` and `SpaceId`.

**The interface of `Space`, for T2** (2026-12-30, before the code). Where it differs from the text above, this holds.

```
pub struct Space { number: SpaceId, aspace: AddrSpace, changing: QLock<()>, layout: IrqLock<Contents> }
struct Contents { segments: Segments, attached: Vec<Attached>, text: Option<Hold> }

Proc.space: Option<Arc<Space>>      in place of segments, aspace, text, attached; None for a kernel process
Proc.has_left: bool                 set when it leaves the space as it ends; an exec changes the space in one hold instead
Table::is_alone(idx) -> bool        whether no other process is a member of the space of that one
proc::space_of(pid) -> Result<Option<SpaceId>>      None for a kernel process
proc::read_memory(pid, space, addr, buf), write_memory(pid, space, addr, bytes)
```

- **Members are not counted, but looked up.** A member is a process in the table that has the space and has not left it. `procs` guards both, so a walk of the slots in one hold tells how many there are, and no count can go
  wrong. A join (`rfork` with `RFMEM`) puts the child into the table in one hold. So whoever asks `is_alone` and acts on it in the same hold can't have a join come between. M20 asks it like that for a change of user, and in the same
  hold whether the descriptor group is its own.
- **Leaving** sets `has_left` in one hold, which also tells whether it was the last. The last one unmaps what is attached and the text, as a process. A process that is Broken stays a member until it is freed.
- **Freeing.** Each member gives back its reference by `space::release`, after its CPU has unloaded the root. Whoever drops the last one calls `aspace_free`, with no lock held and interrupts enabled. That is a function and not `Drop`, since a
  drop could come in any hold. A `Space` that is dropped without it is an error that the test build reports.
- **Three locks and not two.** `changing` as above. `layout` is for the lists alone: it is held shortly, takes nothing inside and **may be taken inside `procs`**, as a debugger looks at the lists there. The lock for the **entries** comes with
  T3. It is held while a page is copied, and is never taken inside `procs`. Order: `changing`, `procs`, `layout`; and `changing`, entries, `page_alloc`.
- **An open `mem` keeps no memory.** It keeps the `SpaceId` of the open, which is never used again. A read or write fails with `process runs another program now` if the process has another space by then, and as before if it has ended. So
  nothing opened on one program ever reaches the next one, which is what M20 wants, and nobody can hold the memory of ended processes, so no limit is needed. What is lost: the memory of a process that has ended can't be read any
  more through a file that is still open. Nothing in r9 does that; a debugger has the Broken one.
- Read by r9-spike1-da against `users.md`: it does for M20. A change of user without an exec keeps the space and its number, so M20 refuses a `mem` from before by the user.
- Until T3 a read of another's memory stays as it is, in one hold of `procs` with the process still. With T3 it takes a reference for each piece and the lock of the entries.

**T3 is done** (2026-12-30). The lock for the entries is in `aarch64/src/aspace.rs` and not in `Space`, because all that needs it is there, and `own_page` knows only what is loaded. It may be taken inside `procs`, which this section excluded: `/proc/<pid>/mem` copies up to a page under `procs`
as it did before, and nothing is taken inside but `page_alloc`, so there is no cycle. So reads of `mem` take no reference either. A page that the program can write already, as the CPU translates it, needs no lock. A fault for want of a translation looks again, for reads, fetches and writes, by the program and by the kernel's copies. Not tested until T4: a **program** that meets a page in motion, as two
programs can't have one space before that.

**Settled for T4** (2026-12-30), after the review of T3. None of it can happen while a space has one member. All of it is written with T4; point 3 is at `RFORK` in `lib/syscalls.rs`.

1. **A write to text needs all members off their CPUs.** `write_memory` to a text segment looks, in its one hold of `procs`, whether any member of the space has a CPU, and fails with `process is running` if one has. No process gets a CPU without `procs` (`pick_next`), so none can start meanwhile. All come
   back to their programs by an exception return, which does what the `isb` is for. So no CPU is interrupted for this, and an instruction is never changed under one that runs it, which the Arm ARM allows only from and to a few kinds. A write to data needs no such thing.
   - What this leaves: a breakpoint is in the text of **all** members, and one that nobody debugs ends the program there, as a breakpoint without a debugger is a fault. The step over a breakpoint takes it out for a moment, in which a neighbour could pass. So `db` has to stop all members and wait for
     all. That is a task of its own after T5, **wanted**: `db` and threads. Until then `db` can look at a program with threads and at its crash, but not run it with breakpoints.
2. **A copy that fails after a sleep fails the call.** The call gives `no memory` or `bad address`, and what it took from a pipe is gone. A neighbour that unmaps the buffer has a fault in the program. One that forks at the wrong moment while memory is short is nobody's fault, but then a plain write of the
   program would end it. The program hears of it, so nothing is lost in silence. Holding `changing` over the call is no way out: a read of the console would keep every neighbour's `brk` waiting. The comment at `check_writable` is to say so. Test: a fork by a neighbour while a read sleeps, with memory and without.
3. **A fork has what the forker could know of.** Whatever a neighbour wrote before something that the forker has seen, by a lock or an atomic, is in the child, as it was written before the fork began. Other writes of neighbours during the fork may be there or not, one by one, in any order. So data under a lock that the
   forker holds is whole in the child, and that is all that T8 needs for the heap. Data that neighbours share without a lock isn't, and the child, which has only the one thread, must not count on it. A picture of one moment would need all members stopped for the whole fork. Goes into fork(2).
4. **The kernel copies memory that a neighbour may write only by the assembly of `usercopy.rs`**, which Rust's rules for races don't reach. Two places have to change: `arch_aspace_copy_out` and the write to a page of data in `arch_aspace_write`. `copy_page` may stay a plain copy: a page that is
   to be copied is read-only in every space that has it, and the lock keeps it so. The words "no process runs in the space meanwhile" at `aspace_copy_out`, `aspace_write`, `aspace_fork_pages` and `own_page` in `port/src/arch.rs`, and in the head of `inspect.rs`, go with that.

Copies to and from user memory are made by a routine that may fault: unprivileged loads and stores (`ldtr`, `sttr`), so that
the hardware checks what the program may do, and a table that sends a fault there to an error return. The copy then resolves the fault as a
program's would be, and goes on or fails.

**What assumes one process to an address space:**

| Where | Assumes | Change |
|---|---|---|
| `port/src/umem.rs:37`, `:57` | no fault after the check: "a kernel bug and may panic"; nobody writes meanwhile | A neighbour can unmap in between, or write, which is a race in Rust's terms. The copy that may fault, in assembly |
| `umem.rs:69` | only a fork of the process itself makes its pages shared again | A neighbour's fork does too, while a read sleeps. The copy takes the page again |
| `aarch64/src/trap.rs:479` | only a write that a permission stops is tried again | While `own_page` moves a page (`aspace.rs:663`) the entry is invalid, and a neighbour's **read** faults and would kill it. Look again under `space`; end only if the entry really forbids it |
| `aspace.rs:21`, `:639` | one CPU changes the entries | Two writes to one page would copy it twice and free it twice. The lock |
| `aspace.rs:654`, `pagealloc.rs:183`, `aspace.rs:459` | nobody adds a share, or maps, meanwhile | A neighbour's fork does; two would make one table twice. The same lock |
| `aspace.rs:43` | one CPU has the root loaded | The last reference goes after the unload |
| `port/src/proc/mod.rs:336` to `:344` | segments, space, text and attached memory are the process's | Into `Space` |
| `mod.rs:562`, `:574`, `:674`; `port/src/syscall/process.rs:138` (`brk`); `port/src/proc/attach.rs:93`, `:118` | only the process changes its layout between two holds | `changing` over the whole of each call |
| `attach.rs:130` | who ends unmaps all, **the text too** | Only the last member; others unmap their stack |
| `port/src/proc/exit.rs:54` to `:64`, `:93`, `:106` | an end or a kill is of one | The end of all |
| `port/src/proc/note.rs:385`, `:391`, `:397` | the reason is the process's own; a kill is `killed` | The reason in the space first |
| `port/src/proc/fork.rs:192` to `:209`, `:246` | "Neither space changes meanwhile" | `changing` over the fork, `space` in each stretch |
| `fork.rs:297` to `:300` | the child has a space of its own | With `RFMEM` a reference, and a `UserEntry` |
| `port/src/proc/exec.rs:260`, `attach.rs:167` | the old space is free after an exec | Leave it as an ended member does |
| `port/src/proc/sched.rs:434` to `:445` | an end frees the space | Drop the reference |
| `port/src/segment.rs:182`, `:235` | one stack | A kind of its own for thread stacks, with a free page below |
| `spike/smp-audit.md`, "segments of a process", "user programs" | only the process changes them; one thread | Write both anew |

What needn't change: `after_switch` unloads the root each time, so a switch between neighbours flushes the TLB, which is slow but right. Tables
stay until the space is freed, so no CPU walks a freed one. `errstr` is of each process.

### 7.5 libr9

Each process has a block that `TPIDR_EL0` points to: whether a handler runs, the output buffers, its name, and what a join needs.
`_start` sets it to a static one for the first process.

| Where | Now | Then |
|---|---|---|
| `allocator.rs:22`, `:29` | "a process has one thread" | A mutex around the heap |
| `syscall.rs:134` | `CURRENT_END`, no ordering | Under the heap's mutex, and `sbrk` takes it too |
| `note.rs:42` | one `IS_HANDLING` | In the block; else a handler in one stops the heap of all |
| `note.rs:38` | `on_note` sets the handler of the caller only | `enter` is installed before the first thread. A thread goes on after a group's note, and its call fails with `interrupted`; the first process runs the handlers |
| `output.rs:13` | one set of buffers, written before every wait | In the block. One lock would be held in a write to a full pipe and stop all. `Output` is not `Send` |
| `error.rs:9`, `:12` | `OneThread` | A mutex and an atomic |
| `one_thread.rs:15` | `Sync` for anything | Goes away in `libr9` |
| `error.rs:68`, `lib.rs:172` | `exits`, a panic | `exitsall`; only the end of a thread uses the plain call |
| `process.rs:21` | `fork` | Holds the heap's mutex over a fork with a copy, so the child's heap is whole. The child may run only until its `exec` with other locks unknown |

`user/libc` and Doom say "a process has one thread" too (`user/libc/src/stream.rs:216`, `user/doom/src/main.rs:48`). They stay so and start no threads.

### 7.6 The library

A crate `lib/thread`, `no_std`, over a small trait of two functions, wait and wake, so that it runs on the host. `libr9` gives it the system calls.

- `Mutex` (one word: free, held, held and waited for), `Condvar`, `Semaphore`, `Once`. All waits go on after `interrupted`, and those with a
  limit have a name of their own. No poisoning, since a panic ends all.
- `semacquire`, `tsemacquire` and `semrelease` as the manual has them, with an `AtomicU32`.
- `spawn(stack, f)` with a handle to join, and `scope`. Threads are made with `RFNOWAIT`. A join waits for a word in memory that both hold.
  The last wake may be at an address that is freed by then; 7.2 allows it.
- `Channel<T>` with room for n, or none, as in Plan 9. Closed when all senders or receivers are gone. `select` over sends and receives, with a
  limit. A sleeper has one word, and is on the list of each channel.
- Reading files beside channels: a thread for each file that sends what it reads. That is what an `ioproc` is.

## 8. Testing

| With | What | What it can't |
|---|---|---|
| Host tests | `Space`, ends, an exec, a fork in each order; each failure of memory; the keys | real CPUs |
| loom <https://docs.rs/loom/latest/loom/> | all of `lib/thread` with 2 or 3 threads, over a model of the two calls; and that model with a note and a deadline | all of `Relaxed`; many threads. Set a bound of 2 or 3 preemptions |
| Miri with many seeds <https://github.com/rust-lang/miri/blob/master/README.md> | races, borrows of `scope`, stale atomic reads | all orders |
| Self-tests in QEMU | copies on write, unmaps, forks and ends by neighbours on 4 CPUs | missing barriers: x86 hides them (`smp-audit.md`) |
| The Pi | the same for an hour, and all timings | |

A good test takes away one lock or one broadcast and sees the test fail. Keep `ulimit -v` and `timeout` around such runs.

## 9. Subtasks

Each is about a day of an agent's work or less. All architectures build without warnings after each.

| # | Work | Done when |
|---|---|---|
| T1 | Copies of user memory that may fault, in `umem` and aarch64 | A self-test unmaps the page under a copy and gets `bad address`; the timing of `read` is no worse |
| T2 | `Space` with `changing` and `layout`, still one member each; `/proc/<pid>/mem` is of the space of the open | No test changes its meaning; a target that ends during a read does no harm; the leak checks pass; the audit has the new locks |
| T3 | The lock `space`, and faults that look again | Two kernel processes write and read the same copied pages on 2 CPUs with no fault and no lost page; without the lock it fails |
| T4 | `RFMEM`: entry, stack, argument; `exits` of one; the last one frees; the four points of 7.4 | A self-test starts and ends 10 000 of them and all memory is back; a stack that overflows faults |
| T5 | The end of all, `exitsall`, `exec` of one; what is attached to a Broken member | Tests of each row of 7.3, each against a fork, a sleep and a run on another CPU; a fault of one of three leaves one Broken process and no leak after `broke` |
| after T5 | `db` and threads: it stops all members and waits for all | A breakpoint in a program with two threads stops both, no thread passes it during a step over it, and the program ends as without `db` |
| T6 | `waitword`, `wakeword` | Host tests of 7.2, 1 to 4, also with a wake and the deadline in one tick; two programs meet in a `#g` segment; two processes pass a turn a million times |
| T7 | `libr9`: the block, notes, output buffers | The self-tests pass; a note in one thread doesn't stop another's allocation |
| T8 | `libr9`: heap, `sbrk`, reports, `fork`, `exits` | 4 processes allocate for a minute while one forks and execs |
| T9 | `lib/thread`: `Mutex`, `Condvar`, `Semaphore`, `Once`, the names of semacquire(2) | loom and Miri pass; an ordering that is made weaker fails |
| T10 | `spawn`, join, `scope` | `scope` lends its stack in a self-test and under Miri; a panic in a thread ends the program with `panic` |
| T11 | Channels and `select` | loom for 2 senders and a receiver, close and limit; a prime sieve on r9 |
| T12 | Stress, the Pi, the audit, timings against pipes | 500 boots and an hour on the board; the table of timings is in this sheet |

T1 to T3 change nothing that a program sees, but for an open `mem` after an exec, and can be merged by themselves. T9 needs only the interface of T6 and can run beside T2 to T5.

## 10. Decisions for the user

1. **A fault or a kill of one ends all.** Recommended. Plan 9 lets the others go on after a fault or a kill, and kills all of them when memory runs out (seen in its source; the manual says neither).
2. **The stack is shared, and the child starts at an entry**, not after the call as in Plan 9. Recommended: safe Rust needs it. C written for Plan 9's `rfork(RFMEM)` would have to change.
3. **The kernel has `waitword` and `wakeword`; semaphores and `rendezvous` are functions.** Recommended. The other way is Plan 9's three calls,
   closer in name, with more in the kernel and timeouts that are harder to get right. `rendezvous` is written only when a program wants it.
4. **A thread is a process; no coroutines.** Recommended. The price: a slot, a kernel stack and a stack each. With the 64 slots of then for the whole machine
   that is little, so `NPROC` should become 128 in T4, once its cost at each tick is measured.
5. **loom as a dependency from crates.io, for tests only.** Recommended. Nothing of it gets into r9.

## 11. Not verified

- How Go's threads are made on Plan 9.
- The facts marked above: the Cortex-A72 without LSE, what `std` needs in full, QNX's fault of a thread.
- Two searches for Go on Plan 9 gave links to source code with a summary by the search tool. None was opened, and nothing here is from them.
- No code was run for this sheet. That `ldtr` and `sttr` are as fast as the copy now is for T1 to measure.
