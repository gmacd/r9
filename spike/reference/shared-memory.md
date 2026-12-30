# Processes that share memory: a review for M18

Written on 2026-12-30 for `milestones/M18.md`, from manuals, papers, specifications and design documents, in our own
words. No source code of a kernel or another project was opened. **Unverified** marks what is from memory or was
not found in a source. File and line numbers are of `plan-m17` at 5977378.

In short:

- Processes in one memory share **all** of it, stacks too. Plan 9's private stack at one address doesn't go with Rust.
- `rfork` with `RFMEM` gets an entry address, a stack size and an argument. The kernel makes the stack and frees it.
- The kernel has one way to wait: sleep while a 32-bit word has a value, and wake those who sleep on it. Plan 9's
  semaphores and `rendezvous` are library functions over that.
- One that calls `exits` ends alone. A fault, a kill or an unhandled note ends all of them.
- Most of the work is in the kernel: a page fault that is harmless today would kill a neighbour, and an unmap by a
  neighbour in the middle of a kernel copy would panic.

## 1. Plan 9 and 9front

**rfork(2)** <https://9p.io/magic/man2html/2/fork>
- `RFMEM` shares data and bss, and goes only with `RFPROC`. Stack segments are not affected.

**The paper** <https://9p.io/sys/doc/9.html>
- One kind of process; what is shared is chosen bit by bit. The stack is always copied on write.
- A program that must not block makes a helper process for the slow read.
- All synchronisation is built on `rendezvous`; spin locks are in a library.

**rendezvous(2)** <https://9p.io/magic/man2html/2/rendezvous>
- The first of two with one tag sleeps; the second wakes it and they exchange a value. Interrupted, it gives `~0`.

**semacquire(2)** <https://9p.io/magic/man2html/2/semacquire>
- `semacquire(addr, block)` waits until the integer is positive and takes 1. It gives 1, 0 (not to be had, and not to
  block) or -1 (interrupted). `tsemacquire(addr, ms)` waits that long at most. `semrelease(addr, count)` adds, never
  blocks, and gives the new value. The memory may be shared by `RFMEM` or by `segattach`.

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
- Spin locks are discouraged. After failures `lock` sleeps, first 0 ms, later up to a second.
- `rsleep` gives up its `QLock` and sleeps in one step. A fork with a lock held in shared memory is an error.

**thread(2)**, **ioproc(2)** <https://9p.io/magic/man2html/2/thread> <https://9p.io/magic/man2html/2/ioproc>
- Procs are processes made with shared memory. Threads are coroutines in one proc and switch only when they wait.
- Thread stacks are in shared memory, so pointers to variables on them are good in every proc.
- Channels carry messages of one size, with or without a buffer. `alt` waits for one of several.
- A blocking system call stops all threads of its proc, so an `ioproc` makes it in a proc of its own.
- `threadexits` ends a thread, `threadexitsall` the program. `procexec` replaces one proc, which has only one thread.

**notify(2)** <https://9p.io/magic/man2html/2/notify>
- The handler belongs to a process, and a fork keeps it. The page doesn't say what notes do to those who share memory.

**9front**: its manual (man.9front.org) refused the download, so all of it is unverified: the same calls, with
`semacquire` and `tsemacquire`, and `RFNOMNT` in `rfork`.

**Go on Plan 9** <https://go.dev/wiki/Plan9>
- It needs a kernel with `tsemacquire` and `nsec`: a runtime wants a wait with a limit and a monotonic clock. That each
  of its threads is an `RFMEM` process with a semaphore of its own is unverified.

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
| `exec` of one leaves the others (Plan 9) | A thread can start a command without a copy of the memory |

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
number (unverified). Without it the call is as today.

- Only with `RFPROC`. All other flags mean what they do now. The child is an ordinary process with a pid, its own error
  string, current directory, alarm and notes.
- The kernel maps `stack_len` bytes, rounded up to pages, from 16 KiB to 2 MiB, with an unmapped page below. They are
  zeroed and mapped at once, as all memory is.
- The child doesn't return from the call. It starts at `entry` with `arg` in x0 **and** in `TPIDR_EL0`, `sp` at the
  top of its stack, all else 0. So no note can come before its thread pointer is set.
- It has the caller's note handler and doesn't inherit a handler that is running.
- Errors: `bad flags`, `bad address` (the entry is no text), `interrupted`, out of memory, stacks or processes. Nothing is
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
never reads the word, and an address that isn't mapped wakes nobody.

**The key** is the space and the address, or for attached memory its segment and the offset, so that programs with one `#g`
segment meet. Not the physical page: a copy on write changes that.

**No wakeup is lost**, because:
1. The waiter reads the word, compares and marks itself asleep in one hold of `procs`. r9 may do so under a spinning lock,
   where Plan 9 could not, since user memory is always resident. If the read faults it lets go, resolves the fault and starts again.
2. The waker changes the word first and then takes `procs`. If its hold is first, the waiter's read sees the change. If the
   waiter's is first, the waker finds it asleep.
3. A process that a wake has taken off its sleep returns 0, also if a note is due by then. The note comes after the return.
   So a wake is never spent on one who reports `interrupted`. `sleep.rs:134` has the same order.
4. A wake is lost with a process that is killed before it acts on it. In one space all die, so nobody waits for it. In a
   shared segment another program can hang, as with any lock there.

The sleepers are found by a walk of the process table, which has 64 slots. Without contention nobody enters the kernel, which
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

- **Why all die**, unlike Plan 9: the dead one may hold a lock, or have half changed the heap. Its stack may be lent to others,
  who would read freed memory. And the parent waits for the first process and must hear of the fault.
- The end of all: in one hold of `procs` the reason is put in the space, and each member is marked to die and woken. `rfork`
  looks for the mark in the hold that makes the child (`fork.rs:257`), so none is born after. The CPUs they run on are interrupted,
  or it takes until the next tick. One in a sleep that can't be interrupted ends later, and the memory stays until then.
- **Notes** go to one process. A note to a group goes to each member, threads too. A thread stays in the group, so
  that ^C also reaches the commands it starts.
- Children belong to the process that forked them. When a thread ends, nobody can wait for its commands.
- `exec` closes the `OCEXEC` descriptors of a shared group for all (`syscall/exec.rs:159`), so whoever starts a command takes `RFFDG`.
- The first stack stays until the space goes: `args` points there.

### 7.4 The kernel

A new `Space`, held by `Arc` in each process: the `AddrSpace`, the segments, what is attached, the text, the thread stacks, how
many members still run, and the reason of the end. Two locks:
- `changing`, a `QLock`: one `brk`, attach, detach, stack or fork at a time.
- `space`, an `IrqLock` for the entries and the list. Inside it only `page_alloc` is taken. It is never taken inside `procs`.

Two counts, since two things end. The last **member** that leaves unmaps what is attached and the text, as a process, because that may
sleep. The last **reference** goes in `give_back`, after that CPU has unloaded the root, and only then `aspace_free` runs.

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
| T2 | `Space` with its counts and `changing`, still one member each | No test changes its meaning; the leak checks pass; the audit has the new locks |
| T3 | The lock `space`, and faults that look again | Two kernel processes write and read the same copied pages on 2 CPUs with no fault and no lost page; without the lock it fails |
| T4 | `RFMEM`: entry, stack, argument; `exits` of one; the last one frees | A self-test starts and ends 10 000 of them and all memory is back; a stack that overflows faults |
| T5 | The end of all, `exitsall`, `exec` of one | Tests of each row of 7.3, each against a fork, a sleep and a run on another CPU |
| T6 | `waitword`, `wakeword` | Host tests of 7.2, 1 to 4; two programs meet in a `#g` segment; two processes pass a turn a million times |
| T7 | `libr9`: the block, notes, output buffers | The self-tests pass; a note in one thread doesn't stop another's allocation |
| T8 | `libr9`: heap, `sbrk`, reports, `fork`, `exits` | 4 processes allocate for a minute while one forks and execs |
| T9 | `lib/thread`: `Mutex`, `Condvar`, `Semaphore`, `Once`, the names of semacquire(2) | loom and Miri pass; an ordering that is made weaker fails |
| T10 | `spawn`, join, `scope` | `scope` lends its stack in a self-test and under Miri; a panic in a thread ends the program with `panic` |
| T11 | Channels and `select` | loom for 2 senders and a receiver, close and limit; a prime sieve on r9 |
| T12 | Stress, the Pi, the audit, timings against pipes | 500 boots and an hour on the board; the table of timings is in this sheet |

T1 to T3 change nothing that a program sees, and can be merged by themselves. T9 needs only the interface of T6 and can run beside T2 to T5.

## 10. Decisions for the user

1. **A fault or a kill of one ends all.** Recommended. Plan 9 lets the others go on (its manual doesn't promise either).
2. **The stack is shared, and the child starts at an entry**, not after the call as in Plan 9. Recommended: safe Rust needs it. C written for Plan 9's `rfork(RFMEM)` would have to change.
3. **The kernel has `waitword` and `wakeword`; semaphores and `rendezvous` are functions.** Recommended. The other way is Plan 9's three calls,
   closer in name, with more in the kernel and timeouts that are harder to get right. `rendezvous` is written only when a program wants it.
4. **A thread is a process; no coroutines.** Recommended. The price: a slot, a kernel stack and a stack each. With 64 slots for the whole machine
   that is little, so `NPROC` should become 128 in T4, once its cost at each tick is measured.
5. **loom as a dependency from crates.io, for tests only.** Recommended. Nothing of it gets into r9.

## 11. Not verified

- All of 9front, and how Go's threads are made on Plan 9.
- The numbers and facts marked above: `RFMEM`, the Cortex-A72 without LSE, what `std` needs in full, QNX's fault of a thread.
- Two searches for Go on Plan 9 gave links to source code with a summary by the search tool. None was opened, and nothing here is from them.
- No code was run for this sheet. That `ldtr` and `sttr` are as fast as the copy now is for T1 to measure.
