# r9 on four cores: the audit

What was written before four cores ran processes, read again for them (M8-T7). Read the order
of the locks before you add one.

## The order of the locks

Two kinds:

- **Sleeping** (`QLock`): the process sleeps while it waits, and may sleep while it holds it.
- **Spinning** (`IrqLock`): interrupts are off while it is held. Nothing sleeps under one.

The rules:

1. A sleeping lock is never taken with a spinning one held. A spinning one may be taken in a sleeping one.
2. Take a spinning lock only if it is to the right of all that you hold.
3. A leaf takes nothing inside. Use `with_leaf`: in a host test of `port` it panics when another lock is taken in it.
4. Drop a `Chan`, a group or a `Vec` of them after the hold, not in it: its close may sleep.
5. Wake after the hold. `wakeup` takes the process table.
6. The condition of a sleep runs with the process table held. It may take only locks under which
   nobody takes the table or wakes anyone.
7. What an interrupt handler takes must be an `IrqLock`. No handler takes a `QLock`.
8. Add no lock that every CPU takes at each tick or interrupt. When the host of an emulator has stopped the CPU that
   holds it, all others wait. One that only has the next turn keeps them for some microseconds (S-93). `procs` is such a lock still: an interrupt
   from user mode takes it, an idle CPU after each tick, and CPU 0 to wake sleepers (S-37).

| First | Then, inside it |
|---|---|
| `qlock` (the inside of each `QLock`) | `procs` |
| `procs` | in a condition: `pipe`, `session`, `input`, `virtio-blk`, `sd events`, `xhci`, `keyboard`, `mouse`, `audio` |
| `hdmi` | `audio`; `procs`, to wake the writer; `cons`, when it prints |
| `procs` | in the making of a process: `kstack_slots`, `kstack_stacks`, `kernel_pagetable`, `page_alloc` |
| `session` | `fid` |
| `srv` | `chan` |
| `fd`, `ns` | the same lock of a new copy, which nobody else has yet |
| `procs` | `layout`, for a look at where the segments are, or one change of them |
| `procs` | in the read or write of another process's memory: `as_roots`; `entries` |
| `entries` | `page_alloc`. Nobody takes two of them |
| `as_roots` | `page_alloc` |
| `kernel_pagetable` | `page_alloc` |
| `rp1` | `gic`; `cons`, when it prints |
| any | `global_alloc`, by an allocation; `cons`, by a print. Neither takes another |

Each goes from the left to the right only, so there is no cycle. A panic prints with any lock held: it takes
`cons` by force after a wait that ends.

Sleeping locks inside each other:

| First | Then |
|---|---|
| `changing` of a space | nothing |
| `writing` of a disk | `turn` of its driver |
| `vars` of an environment | `vars` of its new copy |
| `starting` of a session | the pipe's `readers` and `writers` |
| `writing` of a session | the pipe's `readers` and `writers` |
| `listing` of a file | `writing` of its session |
| `reading` of a Chan | what its device takes |

## Every spinning lock

"IRQ" says whether an interrupt handler takes it. None is held for longer than it says.

| Lock | Guards | IRQ | Longest hold |
|---|---|---|---|
| `procs` | process table, run queue, idle marks, sleeps | yes | a walk of the table; the making of a kernel stack; a copy of 4 KiB out of another space, with two changes of the root table; a write of 4 KiB into another space, with the copy of a page and its cache work besides; a wait for `entries` before either |
| `layout` | where the segments of a space are, what is attached, its stacks, and its text | no | a walk of the 176 there can be, 128 of them stacks; to find a place, up to that number squared, by one that attaches or starts a member; leaf |
| `entries`, one for each space | the entries of its page tables | no | 64 pages unmapped or forked, each with a flush on all CPUs, or mapped, each cleared first; a write to text, with the copy of a page and its cache work. A CPU that waits has interrupts masked for as long |
| `texts` | the table of shared texts | no | a walk; leaf |
| `crashes` | the records of the last 8 crashes | no | a copy of all of them, some 5 KB; leaf |
| `input` | the console's line and its echo | yes | one byte or character; leaf |
| `cons` | the UART's output | yes | one print, at the speed of the line |
| `boot` | the slice of the archive | no | a copy of the slice; leaf |
| `srv`, `segments`, `mnt` | tables of names | no | a walk |
| `session`, `fid` | tags and clunks of a 9P session | no | a walk of the tags |
| `pipe` | one pipe's state and rings | no | a copy of 8 KiB or less; leaf |
| `fd`, `ns` | a descriptor group, a mount table | no | a copy of the table, or a reference to each Chan in it |
| `chan` | a Chan's state | no | a few fields; leaf |
| `watchdog` | the countdown and its registers | no | a few registers |
| `virtio-blk`, `sd events` | what a disk has said | yes | a walk of the slots; leaves |
| `disk partitions` | a disk's partitions | no | a walk |
| `global_alloc` | the kernel heap | none does yet, but it may | a walk of the large free blocks; a copy in `realloc` |
| `page_alloc` | the bitmaps, and how many share a page | no | a walk of the bitmap |
| `kernel_pagetable` | the kernel's page tables | no | the map of a stack or a device |
| `kstack_slots`, `kstack_stacks` | kernel stacks | no | a few words |
| `as_roots` | the root of each space | no | the clear of a page |
| `fork_states` | registers for a child | no | a copy; leaf |
| `gic` | the enabling of an interrupt, with its handler | no | a few registers |
| `rp1` | interrupts of the RP1 | yes | a few registers |
| `xhci` | a controller's rings, ports and devices | yes | the events that wait; leaf |
| `keyboard`, `mouse` | what waits in `#i` | no | a message; leaf |
| `audio` | the samples that wait, and the volume | yes | a copy of 256 frames; leaf |
| `hdmi` | which period of the ring is next | yes | the periods that were played: 4 at most |
| `usb vectors`, `usb stopped`, `usb memory` | a controller's start and its end | no | a few words |
| `selftest` | a self-test's note | no | leaf |

`MAILBOX` is the only plain `Lock`. Only boot asks the mailbox, on CPU 0 and not from a handler, so nobody waits
for it and leaving interrupts on is right. It is held for a whole exchange, which has no limit. If a process or a
handler is ever to ask, it needs a lock that sleeps, and a limit.

## Every sleeping lock

| Lock | One at a time |
|---|---|
| `READERS` | reads of the console |
| `WRITERS` | writes to the console by processes |
| `reading` of a Chan or a union | reads that move its offset |
| `readers`, `writers` of a pipe | reads and writes of one direction, so a write stays whole |
| `starting`, `writing` of a session | the exchange of versions; a request that takes its tag and is sent |
| `listing` of a mounted file | reads of a directory |
| `vars` | an environment group |
| `Framebuffer` | flips and draws |
| `writing` of a disk, `turn` of a driver | writes to its table; a request when the device has room for one |

## No lock

| What | Why it is right |
|---|---|
| `Once` values: `REGS`, `CONSOLE`, `SCREEN`, `DISPLAY`, `WATCHDOG`, `CARD`, `DEVICES`, `BUS`, `CONDUIT`, `RESET` | written once, with release, and read with acquire |
| `FATAL` | who panicked first, and what each CPU does. Each side writes its own and then reads the other's, which only `SeqCst` makes right |
| `is_live` of the SD controller | set once, with release, and read with acquire |
| the temporary page of each CPU | used with interrupts off |
| `MACHES`, `LOADED_USER_ROOTS`, `TICKS`, `EMERGENCY_STACKS` | one for each CPU, and used with interrupts off. `preempt_due` is set by others too, under `procs` |
| `Mach::clock`, the time that the running process has run since its pick | only its CPU reads or writes it, with interrupts off, also for the `status` of a process: of one that another CPU runs, `status` has what the slot had at the last switch. It goes into the slot in the hold that `sched` had already, so the entries to the kernel and the returns take no lock for it |
| `CONTEXTS` | the CPU that has the process; it goes on through `procs` |
| `Cons::uart`, `EARLY_UART`, `LOAD_OFFSET` | written before the others start |
| `STARTUP`, `AFFINITIES`, `CONTROLS` | CPU 0 writes them before it calls the CPU that reads |
| `ARRIVALS`, `ALL_HERE`, `MAY_RUN` | release and acquire |
| `HANDLERS` | each set once, before its interrupt can be raised. The handler is looked up by the ID that the CPU has read, so after it |
| `INTERFACES` | each CPU writes its own before it is ever marked idle, and is called only after |
| `RINGS` | the lock of the pipe |
| `NEXT_PATH`, `NEXT_INSTANCE`, `NEXT_NUMBER`, `next_fid`, `next_free_device_va` | a number is only to be new, so one atomic step is enough |
| the reset keys | a load and a store: each source has its own, and one call at a time |
| `Rendez` | touched only under `procs`, but for `is_sleeping`, which is for self-tests |
| `DISPLAY.taken`, `FLIPPED` | one flip at a time, by the lock of the framebuffer; release and acquire |
| riscv64 and x86-64 `static mut` | one CPU runs there |
| user programs | members of one space share all of it, and may use only atomics and system calls until `libr9` is made for them; what forks share is a segment, used with atomics |

`unsafe impl Send` or `Sync`:

| For | Why |
|---|---|
| `Lock`, `QLock` | one holder at a time |
| `Once` | written once |
| `Ring` | used under the pipe's lock |
| `QuickFit` | only behind its lock |
| `SleepPoint`, `Entry` of a session | a pointer that is used under `procs`, or only compared |

## `Relaxed`

| Where | Enough, because |
|---|---|
| `mach`, `sleep`, `sched`, `proc` | read and written under `procs`, or by its own CPU with interrupts off |
| `devmnt`: `msize` | every mount goes through the lock `starting`, under which it is set |
| `devmnt`: `iounit` | set before the file is handed on, by a lock |
| `allocator`: cursor, `used` | the cursor is under the lock; `used` is exact when all is quiet, which is when it is looked at |
| `cpus`, `kmem`, `timer`: `FREQ`, `PERIOD`; `watchdog` | set by CPU 0 before the others start |
| `gic`: `INTERFACES`; `timer`: `TICKS` | see above; one for each CPU |
| `lock`: a failed exchange, and the looks of who waits | nothing is read under the lock before an exchange succeeds, which is an acquire |
| `lock`: the set of CPUs that wait | it is advice on whom to offer the lock to; when it is out of date, others take the lock after a while |
| `lock`: closing a lock | it changes the word in one step, so the last release is still seen by the acquire that finds it over |
| `cons`: `EPOCH`; `devcons`: raw mode | one value that orders nothing else |
| `devcons`: `seized_by` | a CPU looks only for its own number, which only it writes |
| `display`: `taken` | a `dsb` follows |
| the numbers that are only to be new, `told_of_*`, `fatal::is_again` | nothing else hangs on them |
| self-tests | flags, and sums that are read after all have ended |

Two CPUs that write to one device: a lock, or the switch of a process, is enough to have the writes arrive in
order (Arm ARM DDI 0487 N.a, B2.4.2.1). Between two devices it is not; that takes `write32_and_wait`.

## Reads of another process

`regs` and `mem` of `/proc` read a process that may have run on any CPU a moment before (`proc/inspect.rs`).

- **Still** means asleep or Stopped, and `cpu` is `None`. Both are read in the hold in which the copy is made. A CPU clears `cpu` in `leave`, after it has
  switched away and unloaded the space, so then the registers are in memory and no CPU can walk the space. It takes the same lock to be woken, picked, or ended.
- The frame of the last entry from user mode is at the top of the kernel stack, since every way to user mode leaves the stack pointer there: the trap's return, which an exec takes too, and the first run of a process.
  `has_registers` says that there is one. It is set in the hold of `before_user`, and cleared in the hold of an exec that changes the program. After the first the process is either Stopped, with the frame that it is about to
  return through, or can't sleep before it was in user mode.
- The space: its process keeps a reference until it is off its CPU, so it is there in the hold. The lock for its entries is held during the copy, so nobody moves or frees a page of it.
  An `attach` lists the segment before it maps it, and one that ends unmaps what is still listed, so an address in a segment may have no page. The walk finds that out, and the read fails.
- The reader's own space is loaded again before interrupts come on, so the scheduler finds loaded what it left. Each of the two changes flushes this CPU's TLB, as at a switch.

## The user memory of a process

`proc/space.rs`: a process has its `Space` by reference. `rfork` with `RFMEM` gives one to several.

- **When it is freed.** A process gives its reference back in three places, and `discard` frees the space of a fork or an exec that failed, which no process has had: `leave` of the scheduler, after the CPU has unloaded the root; the end of one that is kept after a fault, which no CPU has; and an exec, which unloads the root itself first. A reference that is taken for a call goes
  before the call ends, while the process still has its own. So whoever drops the last one, and `Arc::into_inner` says who, frees an address space that no CPU has loaded. It holds no lock then.
- **What is mapped there from others.** The last member unmaps it before it gives back its reference. The free of the address space leaves out pages of text, and the text goes after it.
- **Order.** `changing` is a sleeping lock and is taken with nothing held. `layout` is a leaf, and may be taken inside `procs`. Under `changing` a call may end the processes that are kept after a fault, which needs no space of a process that runs.
- **The entries** are changed under a lock of the space, `entries` in `aarch64/src/aspace.rs`. It is found by the page of the root table, so two spaces may share one, which costs a wait and nothing else, as nobody takes two. The new space of a fork and one that is freed are nobody else's, and need none.
- **TLB.** A space may be loaded on several CPUs. Each change of an entry is broadcast and waited for (`tlbi vae1is`, `dsb ish`) inside the lock, before a page is given up. Tables stay until the space is freed, when no CPU has it loaded, so no CPU walks a table that has gone.
- **A page that moves** has no entry for a moment. A program's access that finds none, and the kernel's copy for a system call, take the lock and look again; the access is made again if the page is there. A program ends only if it isn't. That can't go round for ever: each time round needs another move by a neighbour.
- **Tested** by `neighbours: self-test`, two processes that write and read the same copied pages. It also has one fork the space while the other writes, and looks for a translation that stayed. It notices the lock left out as a whole, in the fork, in the look again, in `own_page` and in a debugger's copies. It notices a flush of only its own CPU: as a page is moved in 8 boots of 8, after a fork in 40 of 40, in QEMU, where a CPU often forgets more than it is told to. Nobody has a page moved under a reader on one CPU, so the line then says 0. It does **not** notice the lock left out in only one of map, unmap, share and copy in. A page that is taken over, since nobody else has it any more, only gets its permission back; that flush is asked for too, but QEMU doesn't notice when it is left to one CPU.
- **A member's stack** (`proc/stacks.rs`) is mapped and unmapped under `changing`, and is on the list from before it is mapped until after it is unmapped, so nothing else gets the place meanwhile. A member that ends only marks its stack there, on its kernel stack, before it leaves the space, and unmaps it if `changing` is free. Else whoever holds that does: it looks for marks after it has let go, and the mark is made before the attempt, so one of the two sees the other. A copy of the space, made under `changing` too, has the list of that moment, marks too.
- **The end of all.** One hold of `procs` marks every member with the reason, and a member that is marked starts none, as `add_child` looks in the hold that makes the child. A CPU that runs one is interrupted. The first that faults is only `Kept` from then on, so the others' ends don't mark it. The last member that is `Full` unmaps what is attached, and the text unless one is `Kept`; that text goes with the last reference.
- **Text for a debugger** is written in one hold of `procs`, in which no member has a CPU. A process gets one only under `procs`.
- **`picked`** in the table, the slot that each CPU picked last, is only a place to look: whoever uses it checks in the same hold that the process there still has that CPU.

## Writes to another process

`mem`, `regs` and `fpregs` are written only when the process is Stopped and `cpu` is `None`, in one hold of `procs` for each page or set of registers (`proc/inspect.rs`). No lock is new.

- **Why not one that is asleep.** It is inside a call, which may be about to copy from the page, to make it its own, or to write x0 into the frame. A Stopped process is in no call, and leaves that state only under `procs`.
- **The entries** are changed under the lock for them, by the steps of `own_page`, which are right for data whether or not another CPU has the space loaded. A copy of text is mapped only when it can be executed. A page that is the space's own already is written in place, and a neighbour in user mode has had no `isb`: T4 lets text be written only while no member has a CPU.
- **The count of a page.** The space that shares it may give it up at the same moment, on another CPU, under `page_alloc` alone. Then the page is copied though that was not needed, or taken over once the other is gone. A space that has a page can only be joined by a fork of its own process, which doesn't run.
- **Text.** The shared text is never written, since a page that is marked as shared is copied first. The copy is not marked, so the space frees it, a fork leaves it out as text, and nobody else has it.
  Each write cleans the lines of the page and then drops the instruction caches of all CPUs, before the hold ends. The process may be picked on any CPU after that, and its return to user mode is the `isb`.
- **The writer's own space** is loaded again before interrupts come on, as after a read.
- **No page left.** The hold ends with nothing changed, the kept processes are freed outside of it, and the write is tried in a new hold, which looks at everything again.
- **A breakpoint.** Whether somebody waits is read in a hold at the trap, and the process stops in a second one, on its way back. Who waited may have gone in between. Then it is Stopped with nobody waiting, as after a wait that was interrupted.
  A `start` in between takes that stop back, in the hold in which it says so. The process then comes to the breakpoint again.
- **A traced call.** `startsyscall` sets the mark `trace` in the hold that makes the process ready, as `step` does. The process reads it on its way to user mode, in the hold of `next_step`, and leaves in `Mach::traces` whether its next call stops. Only that CPU reads this, at the next entry, with interrupts masked, and the process can't get to another CPU between without `before_user` there. The flag alone decides nothing: `is_to_stop_at` looks at the mark again under the lock, since a `start` may have taken it back.
- **The call's record** (`Stops::call`) changes only under the table lock, by the process itself: at the entry, when the call begins and ends, and cleared on the way to user mode. A reader copies it in one hold, and then reads the memory page by page in others, so the text of a process that isn't kept still may mix two moments.
- **A step.** `step` sets the mark in the slot and SPSR.SS in the frame in the hold in which the process is made ready, so no CPU has it yet. The mark is read in the same hold as the decision to go on.
  MDSCR_EL1 is the CPU's own. It is set after that hold, with interrupts masked up to the `eret`, and cleared at the next entry from user mode, before anything can be scheduled. So no other process returns with it.
  A `start` that comes between the hold and the `eret` takes the mark back: the trap sees that in a new hold, and does nothing. A stop that is asked for then is used up by the end of the step.
- **Stopped, but not yet still.** A process shows as Stopped from the hold in which it marks itself until its CPU has let go of it, and can be neither read nor written then. Who sees the state only in `ctl` or `status` sends `stop` first, which waits for that.

## Stops

`stop` and its like (`proc/stop.rs`) take no lock but `procs`, and add none to the order.

- A process becomes Stopped in the hold of `before_user` that finds the reason, with interrupts masked until it has switched away. A kill, a note and a wait that come before that hold are seen in it. One that comes after finds it Stopped.
- **No wake is lost.** What was asked, who waits and what the waiter is told are read and written under `procs`. The waiter tests what it was told in the hold in which it goes to sleep.
- The waiter is told in the hold in which it happens: `leave`, when the process is still; `die`; or a `start`. So it never looks for the process afterwards, whose slot may be another's by then.
  A pid names the waiter, and it takes its pid out of the slot before it returns, whatever woke it. So a slot never names a waiter that doesn't wait.
- A Stopped process that is started or killed while its CPU still has it is Ready with `cpu` set, as one that is woken early, and `leave` puts it on the queue.
- A Stopped process holds no lock and is in no call. But it keeps its files open, and whoever waits for its end or for an answer of it waits until it is started.
  A kill doesn't end the wait for an answer of a file server: `devmnt` then waits for the answer to its flush, as with any server that hangs. So a client of a stopped server, also a debugger that uses its files, goes on only after a `start` or a `kill` of the server.

## Waits for a word

`waitword` and `wakeword` (`proc/words.rs`) take `layout` for a look, let it go, and then `procs`. No order is new.

- **The word is read under `procs`,** in one load of 4 bytes, by the instruction that the copies of user memory use. It can fault there, and takes no lock then: the trap ends the copy and looks at no table. With `procs` let go, `is_user_page` waits for a neighbour that moves the page, and all begins again.
- **No wake is lost.** The waker's store comes before its hold of `procs`, whose release orders it. A waiter whose hold is later reads it; one whose hold was earlier is asleep in the table.
- **What names the word** is looked up before the hold. If a neighbour detaches the memory in between, the sleeper has a name that nobody uses any more. Numbers of spaces and of shared memory are never used again, so it takes no wakeup from another.
- **An entry** is in the slot of the sleeper and goes in the hold that ends the sleep (`wake_process`), whoever does that. So there is no list to be cleaned after a death.
- **The hold of a `wakeword`** walks the 128 slots and sorts those that match.

## Processes that are kept after a fault

`proc/broken.rs` takes no lock but `procs`, and adds none to the order.

- The process becomes Broken in one hold, with interrupts on before it and then `sched`. From then on nobody makes it Ready: it is on no queue, has no notes and sleeps on nothing.
- **Who frees it.** Whoever changes Broken to Dead under `procs`, so it is one only: a `kill`, a new limit, a shortage, or the CPU of the next that faults. While its own CPU still has it (`cpu` set), that CPU's `leave` finds Dead and frees it. Else the one that made the change does,
  with no lock held and interrupts as they were. It is off every CPU then, so nobody has its space loaded.
- **The free unloads the space of the caller.** A process that does it loads its own again after; the scheduler has none.
- **The parent** collects it only when no CPU has it, and is woken in `leave`, as at the end of any process. Then the slot has no parent. If it is ended first, it becomes a Zombie, and the parent is woken again.
- **A shortage** frees outside `procs`, and waits, by yielding, for those that others are freeing. They need no lock that the caller may hold: only `texts`, `as_roots`, `page_alloc` and `procs`, all held shortly.
- **A shortage that another ends.** The other can be done between the failure and the look, so that there is nothing left to end. `freed_broken` counts, in the hold that ends the process, after its memory is back. When it has changed since before the request, that is tried again.
- `own_page` at a fault in user mode has interrupts masked. They are enabled while the kept processes are freed, which can take long; no lock is held there.

## Two holds, where the second acts on what the first saw

| Where | Why it is right |
|---|---|
| `dup` | the first hold gives a reference to the Chan, not the slot, and the second finds its slot itself |
| `bind`, `unmount` | the place is found and changed in one hold |
| `create`: a file is looked for and then made | when another made it since, that one is opened |
| `remove` with a mount on the file | a bind that comes in between is not held off. It says so, as in Plan 9 |
| `/proc`: a pid is looked up at each read and write | pids are not used again, so it is that process or none |
| `mem` of `/proc`: each page is a hold of its own | each looks again whether the process is still, and where its segments are. What was read before is given |
| a write to `mem` of `/proc`: each page is a hold of its own | as for a read. A process that is started in between has the first pages and not the rest, and the count that is given says so |
| `segment` of `/proc`: the segments, then the holders of the text | the first hold gives a hold on the text. The number is of a moment later |
| `text` of `/proc`: a reference to the file, then the read | the reference keeps it open. If the process ends meanwhile, the reader closes it, with no lock held |
| `#s`, `#g`: made in one hold, filled in the next | the number is not used again, and the second looks for it |
| segments of a space: a look, then the pages, then the list | `changing` is held from the look to the end, by `brk`, attach, detach and fork |
| the last member of a space: it leaves, then unmaps what is there | leaving and the question whether others are members are one hold of `procs`, and a process joins in one hold |
| `mem` of `/proc`: the space at the open, then each page | the number of a space is not used again, and each hold looks whether the process still has that one |
| a write at the Chan's own offset: the range is taken, then given back if the write is short | **wrong**, and older than M8: another may have written the next range, and the write after that goes over it. S-24 |
| a text is looked for, read, then offered | `offer` looks again |
| a 9P session is made, then put in the table | the one that is there already wins, and the new one is dropped |
| pipes: look, then sleep | the condition looks again under `procs` |
| mounts: a tag is taken, then the message sent | `writing` is held over both |
| mounts: a clunk is taken off the list with its tag, then sent | the tag stays taken until the reply, and a clunk goes past `writing`, into room that the pipe keeps for it |
| `is_physpage_shared`, then written | nobody else can add a share of a page that only one space has |
| a disk's partition: opened, written, removed | each in one hold, by a number that is not used again |

## The drivers

- **All device interrupts go to CPU 0.** So a handler never runs twice at once, but it does run beside a process
  on another CPU: what they share needs an `IrqLock`.
- **PCIe**: after boot only read. The one register that selects a device is always given the same value.
- **RP1**: all under `rp1`. The handler of a device runs with it released, and the source is looked at again after.
  A source that was disabled can't be enabled again.
- **Display**: one flip at a time. If a flip gives up after 100 ms while the handler is held up, the next one may
  hear of the flip before it, a frame early. No memory is at risk.
- **`gic::mask`** keeps the handler, as an interrupt may be on its way. No handler is ever taken back.

## What was wrong

| Fault | Fix | What notices |
|---|---|---|
| The kernel heap gave a large block out twice, or lost all large free blocks. One CPU is enough | `QuickFit::unlink` keeps the head of the list | two host tests; the memory self-test |
| The same in the heap's table of allocated blocks, where a free could walk a loop for good with the lock held | the same | a host test; the memory self-test, by a hang |
| Each interrupt on each CPU took the `gic` lock. On an overloaded host QEMU's CPUs then did little but hand it over, for up to 3 s | `irq` looks the handler up without a lock | a stress run, once in 200 boots |
| ^T ^T r could wait for good while other CPUs print | `flush` has a limit | a host test |

## The merge of M13 and M14

- **The console has two sources**, the UART's handler and the process that writes `/dev/kbdin`, and they may run at once.
  Each edits the line in a hold of `input`. One of them owns the echo, writes it, and then wakes the reader and sends the
  note for both. Nothing is read while the echo has an owner. Each source has its own reset keys.
  The price: while the keyboard's process is preempted as the owner, a line and a ^C from the UART wait for it.
- **A panic** stops the other CPUs, prints, and then halts the USB controllers and the sound's DMA. That takes no lock.
  The sound's handler starts its DMA channel again, but it has ended or its CPU has stopped by then.
- **Memory for devices** of USB and of the sound is allocated before the other CPUs start.
- **At the halt** all processes have ended before the check that nobody holds a USB device.
- What a handler shares with a process is under an `IrqLock` in both; the wake comes after the hold.

## Self-tests on all cores

| Test | Uses at once |
|---|---|
| `memory` | the heap, with small and large blocks, and pages, each its own |
| `crowd` | processes, copies on write, a segment; then one descriptor group, one name space, a server that is mounted, one pipe and many |
| `crowd`, stops | three processes stop, start, kill and send notes to the children of three others, which compute, sleep, exec and end; a fourth starts them all |
| in `user` | a process is killed, and is all gone after the wait before a leak check |
| in boot | no other CPU schedules before it may |

Not one looks at a time. None sees a missing barrier: QEMU on x86 hides those.
