# Debugging user programs: what others do, and a design for r9

Taken on 2026-12-30 for M17 from manuals, papers, specifications and articles, in our own words. No
source code of a kernel or a debugger was opened. Each fact has the page where it was read. Marks:

- **unverified**: from memory. Check it before a brief relies on it.
- **search**: read only in a search engine's summary of the page, not on the page.
- **measured**: found here on 2026-12-30, with the toolchain of the tree. Section 5 says how.
- **r9**: what we choose, or what the tree does today.

## 1. Plan 9 and 9front

proc(3), 4th edition (9p.io/magic/man2html/3/proc). A copy of a later page, which has `watchpt` and so
is probably 9front's, is at man.aiju.de/3/proc.

- `mem`: the offset is a virtual address. A transfer ends at the end of the segment. A write needs the
  process Stopped. Kernel memory can be read there too.
- `regs`, `fpregs`: binary, machine-dependent. `kregs` is read only.
- `segment`: a line for each segment: type, flags, start, end, reference count.
- `fd`: the current directory, then a line for each open file: number, mode, type, device, qid, iounit,
  offset, name.
- `text`: stands for the file the process runs, so that a debugger can get at its symbols.
- `ctl`: `stop`, `start`, `waitstop`, `startstop` (start, then waitstop), `hang` (stop after the next exec,
  inherited), `nohang`, `kill`, `close n`, `private` (nobody reads the memory).
- `stop`, `waitstop` and `startstop` block the writer until the process is Stopped or has ended. If a note comes
  for the process meanwhile, it stops instead of taking it.
- `watchpt` (the later page): lines of `type address length`. A write is taken whole or not at all. A hit is the
  note `sys: watchpoint` with the line's number.
- Neither page has `startsyscall`, `syscall` or Broken. ratrace(1) names `/proc/pid/syscall` and `ctl` as its files
  (9p.io/magic/man2html/1/ratrace). That `startsyscall` runs to the next system call is **unverified**.

The rest:

- **Broken**: a process that dies of an error the system caught may linger for a debugger, and holds its memory.
  `broke` prints the commands that end such processes (unix.com/man-page/plan9/1/kill). How many it keeps is in no manual we found.
- **acid** (9p.io/sys/doc/acidpaper.html, 9p.io/magic/man2html/1/acid): a small language. Symbols are variables,
  `*` reads memory and `@` reads the text file. A breakpoint is an instruction written into `mem`; the
  original is read from the text file, so it need not be kept. A step puts breakpoints on all instructions that may
  come next. A write to text gives the process a copy of the segment, so others don't hit the breakpoint. The
  authors' own complaints: one must learn a language, there is too much to type, and names collide.
- **db** (9p.io/magic/man2html/1/db): terse commands: `$c` stack, `$r` registers, `:b` breakpoint, `:s` step.
- **snap** and **snapfs** (9p.io/magic/man2html/4/snap, .../6/snap): a snapshot is a text header and the contents of
  the same `/proc` files, with zero and repeated pages left out. `snapfs` serves it as a `/proc`, so each debugger
  works on it unchanged.
- **ratrace**: the kernel makes the text: pid, name, call, pc, arguments with the first 32 bytes of data, then the
  result, the error string, and the start and stop in nanoseconds.

## 2. QNX

- `/proc/pid/as` is the memory and can be sought. `/proc/pid/ctl` takes the control calls. Only one process at a time
  may have either open to write (qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.prog/topic/process_proc_filesystem.html).
- The calls are binary `devctl`s: stop, run, wait for a stop, registers, map, breakpoints (.../process_Manipulating.html).
- The kernel holds the breakpoints: address, size, kind. Size 0 is a breakpoint, 1 to 8 a watchpoint. Where the
  hardware can't watch, the process is stepped, which "can be very slow" (.../process_DCMD_PROC_BREAK.html).
- `pdebug` is a small agent on the target, over a serial line or TCP; the debugger is on the host. It can give the
  program a lower priority than its own (.../com.qnx.doc.neutrino.utilities/topic/p/pdebug.html).
- `dumper` waits for processes that end badly and writes a core file. It can limit the size, keep the last N, take only the
  stack that failed (`-t`), and put a **backtrace in the system log** (`-b`). The page calls its interface high-risk: it
  can freeze any process and expose its memory (.../topic/d/dumper.html).

## 3. Linux

- **ptrace**: not on descriptors; the tracer takes the place of the parent and hears through `wait`; one tracer only; hard to
  implement right. A maintainer called it "unfixable" (lwn.net/Articles/371501). Attaching sends a SIGSTOP that can race with
  a real one; a stop can make a call fail with EINTR; -1 is data and an error too (man7.org/linux/man-pages/man2/ptrace.2.html).
- **/proc/pid/mem**: writes go past page protection (FOLL_FORCE). There were exploits in 2012 and 2017, and debuggers and JITs
  broke when it was taken away (lwn.net/Articles/983169).
- **pidfd**: a handle to a process that a reused pid can't fool (man7.org/linux/man-pages/man2/pidfd_open.2.html). r9 never
  reuses a pid, so it has no such problem.
- **seccomp notification**: another process decides on a call while the caller is blocked. What it read of the caller's memory
  may change before the kernel uses it, so it is no security control (man7.org/linux/man-pages/man2/seccomp_unotify.2.html).
- **Core dumps**: the kernel started a privileged helper with a pid, and the pid could be replaced. Since 6.16 there is a pidfd
  for the helper, or a socket that a waiting service holds (lwn.net/Articles/1024160). The kernel waits for the helper so
  that `/proc/pid` stays; a bad helper then blocks the reaping (man7.org/linux/man-pages/man5/core.5.html).
- **uprobes**: a probe is a file and an offset, not a process (docs.kernel.org/trace/uprobetracer.html).
- **eBPF**: whether the verifier takes a program is only known by loading it, and the places to attach to are not stable
  (docs.kernel.org/bpf/bpf_design_QA.html).
- **perf**: sampled registers and memory can hold secrets, so access has levels
  (docs.kernel.org/admin-guide/perf-security.html).

## 4. Recent work

**Unwinding**

- Frame pointers cost usually below 1 %, and up to about 10 % in the worst cases. A walk is a few loads
  (brendangregg.com/blog/2024-03-17/the-return-of-the-frame-pointers.html).
- ORC: tables made at build time, 2 to 4 MB for Linux, about 50 % more than DWARF's but at least 20 times as fast. For the
  kernel, frame pointers cost 3.2 % of text and 5 to 10 % on some loads. A frame-pointer walk can miss a caller when the interrupt
  came in a leaf or a prologue (docs.kernel.org/arch/x86/orc-unwinder.html).
- SFrame: the same idea for user programs. Larger than `.eh_frame` by about 20 % on x86-64, and its format still changes
  (maskray.me/blog/2025-09-28-remarks-on-sframe). In mid-2025 it wasn't in the kernel, and LLVM had no support
  (lwn.net/Articles/1029189).

**Symbols**

- GSYM: ranges, line tables and inlined frames only, for fast lookup (llvm.org/docs/CommandGuide/llvm-gsymutil.html).
  One user reports it up to 20 times smaller than DWARF (**search**).
- Go puts a table of functions and lines into each binary, and its traces need nothing else. It is a significant part of
  the binary (golang.org/issue/36313, **search**).

**Rust**

- Nightly has mangled names by the `v0` scheme since 2025-11-21 (blog.rust-lang.org/2025/11/20/switching-to-v0-mangling-on-nightly).
  Demangling has back references that may nest, and Punycode (doc.rust-lang.org/rustc/symbol-mangling/v0.html).
- `debug = "line-tables-only"` is the least for file and line. `-C force-frame-pointers=yes` forces them; without it the
  target decides (doc.rust-lang.org/rustc/codegen-options). The precompiled `core` is not affected, but r9 builds `core` itself.

**Systems**

- Fuchsia: a thread that faults waits while a message goes from handler to handler: debugger first, then thread, process, job.
  A debugger may ask for a second chance after the program's own handlers. With no taker the process is killed
  (fuchsia.dev/fuchsia-src/concepts/kernel/exceptions). *Process limbo* keeps crashed ones for a later debugger, when it is
  switched on; the page gives no limit (fuchsia.dev/fuchsia-src/development/debugger/just_in_time_debugging). That `debug_agent` on the
  target is thin, with symbols only on the host, is **unverified**.
- Hubris: the kernel tells a supervisor of a dead task; that has its memory copied into RAM kept for dumps, and **restarts the task at
  once**. The debugger works on a dump as on a live system. A dump of a task is about 1 MB in the talk's example
  (mattkeeter.com/research/osfc2023.pdf). The debugger knows the system, and was made along with it
  (oxide.computer/blog/hubris-and-humility).
- Minidumps: a small part of a full dump, to be read with the binaries and symbols elsewhere
  (learn.microsoft.com/en-us/windows/win32/debug/minidump-files).
- rr: records on one core and replays exactly. The paper says a port to ARM failed: load-linked/store-conditional loops make the
  counts of instructions vary (arxiv.org/pdf/1705.05937, 5.1). The site now lists some ARM CPUs, Apple M1 and later (rr-project.org).

## 5. aarch64, and what was measured

From Arm's *AArch64 self-hosted debug*, 102120 v1.1 (documentation-service.arm.com/static/63f75e6c7741343f18b6d44f), the
Cortex-A76 manual, r3p1 (.../static/602fa9141e2cbd4091013c48), and AAPCS64 6.4.6
(github.com/ARM-software/abi-aa, `aapcs64.rst`).

- **BRK** always traps and can't be masked. That ELR is then the address of the BRK itself, that its 16-bit number is in the low
  bits of ESR, and that its exception class is 0x3c, are **unverified**.
- **Step**: set MDSCR_EL1.SS and SPSR_EL1.SS, and `eret`: one instruction runs, and then EL1 is entered. It needs the OS lock
  clear. The A76 sets that lock at a cold reset (C1.3.2), and nothing in r9 touches it or MDSCR_EL1. The class of the exception, 0x32,
  is **unverified**. SS is bit 0 of MDSCR_EL1 and bit 21 of SPSR_EL1 (**search**).
- An exception between a load-exclusive and its store-exclusive makes the store fail, so **a stepped atomic loop never ends**.
  GDB steps over the whole sequence instead (**search**: sourceware.org/ml/gdb-patches/2014-03/msg00624.html).
- **Hardware**: the A76 has six breakpoints and four watchpoints (C1.2.2). They are registers of a CPU, so they must move with the process.
- **Frame records**: x29 points to two words, the caller's record and the return address. The chain ends with 0. A platform may allow
  functions without a record. If return addresses are signed, the signed one is in the record.

Measured on the tree: debug builds of programs, made as `xtask` builds them (nightly-2026-11-19, `build-std`, opt-level 1) into a scratch directory.

| | acme | rc | ls |
|---|---|---|---|
| ELF today, bytes | 680,584 | 373,384 | 107,144 |
| the same with frame pointers | 688,776 | 377,480 | 111,240 |
| functions that set x29, **today** | 14 | 10 | 0 |
| functions that set x29, forced | 1,257 | 723 | 214 |
| functions in the symbol table | 1,260 | 725 | 215 |
| ELF with symbols, no DWARF | 1,026,248 | 589,712 | 181,416 |
| ELF with line tables as DWARF | 5,185,600 | 3,543,840 | 1,713,072 |
| names, demangled, with a NUL each | 85,389 | 71,550 | 11,984 |
| lines, packed (address and line as differences) | about 160,000 | about 86,000 | about 17,000 |

- **Today's programs can't be unwound.** They save x29 and x30 but use x29 for other things.
- Frame pointers cost 4 to 8 KiB of file a program. Their cost in time on r9 is **not measured**.
- Names of all 44 programs (without Doom): 719 KB beside 6.4 MB of ELF, 11 %. The 21 programs of the core: 289 KB beside 2.5 MB.
  With zlib the texts are 126 KB and 54 KB.
- A kernel built earlier, in `r9-spike1/target`: 1,579 functions, 120 KB of names, 337 functions that set x29.
- The "lines" row was estimated by a script that packs the decoded DWARF rows. It has no inlined frames; those add to it.

## 6. What to take, and what to avoid

| Take | From | Why |
|---|---|---|
| Files in `/proc`, words in `ctl`, a wait that blocks | Plan 9 | It fits r9, works from `rc`, and can be served by others later |
| Breakpoints by writes to `mem`, with a private copy of the text | Plan 9 | The kernel needs no list of breakpoints |
| Broken; the bound is ours, for the memory | Plan 9, Fuchsia | A crash that is hard to repeat can be looked at |
| A short record of each crash, always | QNX `-b`, Hubris | Costs almost nothing, needs no debugger, and outlives the process |
| The parent hears of the end at once | Hubris | A shell must not hang on a broken child |
| Names in the program's own file | Plan 9, Go | They can't be of another build |
| Snapshots as `/proc` files | Plan 9 | One debugger for live and dead |
| Frame pointers | | One flag, one short walk, and no tables. r9 builds all its code, `core` too |

| Avoid | Why |
|---|---|
| A new parent, signals as stops, one word a call | ptrace's troubles all come from there |
| Writes through protection by anybody, at any time | Linux's exploits. r9 has no users before M20, but the rule "only when Stopped" is needed for the locks anyway |
| A stop that makes a call fail | The debugger would change what it looks at |
| A helper that the kernel starts at a crash | Fails when memory is short, and is a way in. A record in the kernel is enough |
| DWARF on the target | 7 to 16 times the program as measured, and a large parser |
| SFrame, ORC | Tables and tools to solve what one flag solves |
| A demangler on r9 | The host has one at build time |
| eBPF, uprobes, rr | Large, and no need is known. Atomics and four CPUs make rr's way hard on ARM |
| A debugger language | acid's authors found it a burden. `rc` over `/proc` files is our language |
| Kernel memory through `/proc/pid/mem` | No use for programs, and dangerous |

## 7. The design for r9

### Step one: a stack at each crash, without a debugger

1. All programs, C too, are built with frame pointers.
2. `xtask` makes a table of names for each program, and puts it into the ELF as a section that is not loaded.
3. At a fault, the process that dies walks its own stack in the kernel, by the checked `umem::copy_in`, with its own space loaded and no
   lock held. The kernel keeps the last 8 crashes in `/proc/crash`.
4. A panic must be a fault too. Today libr9's panic handler calls `exits("panic")`, and **the place and the message are lost**. It will
   write the message and the place to descriptor 2, then execute `brk` with a number of ours. The kernel gives such an end the
   status `panic`, as now. C's `abort` does the same.
5. `stack` with no argument prints the crashes with names.

This needs no change of process states and no reads across CPUs.

**The walk.** Start with the pc, then take records from x29. Stop at 0, at 32 frames, at an address that isn't a multiple of 8, that isn't
in the stack segment, or that isn't above the last. Every read may fail; then the walk ends. A function that faulted before it set
x29 hides its caller, so x30 is recorded too, and shown as "perhaps" when it isn't the first return address. Look
a return address up as address - 4: a call that never returns may be the last instruction of its function.

### The files

`devproc` has 3 bits for a file and uses 6 of 7 numbers. It needs 5 bits. New files:

| File | Read | Write |
|---|---|---|
| `mem` | bytes at a virtual address, up to the end of the segment | the same, only when Stopped |
| `regs` | 34 words of 64 bits, little-endian: x0 to x30, sp, pc, pstate | the same, whole, only when Stopped. Of pstate only N, Z, C, V are taken |
| `fpregs` | v0 to v31, then fpsr and fpcr as words of 64 bits: 528 bytes | the same, only when Stopped |
| `segment` | a line each: type, `R` if read only, start, end in hex, reference count | |
| `fd` | the current directory, then Plan 9's line for each descriptor | |
| `text` | the file that was executed, opened to read | |
| `syscall` | the call the process is in or was stopped at, as text | |
| `ctl` | why it is stopped, on one line: `stop`, `hang`, `breakpoint`, `step`, `syscall`, `note <text>`, `fault: ...` | the messages below |
| `/proc/crash` (in the root) | the last 8 crashes | `clear` |
| `/proc/broken` (in the root) | how many Broken processes are kept at most | a number, 0 to 8 |

The read of `ctl` is ours; Plan 9 has nothing for it that we found. A record of `/proc/crash`, with a blank line after each:

```
crash 57 rc
why fault: data abort at 0x0 pc 0x1a2c4 status 0x6
text /bin/rc
pc 0x1a2c4
lr 0x1b010
at 0x1b010
at 0x10a40
```

### The messages of `ctl`

| Message | In state | Does |
|---|---|---|
| `kill` | any | as today; also ends a Stopped or Broken process |
| `stop` | live | asks for a stop and waits, as `waitstop` |
| `waitstop` | live | waits until the process is still (below); fails with `process does not exist` if it ended |
| `start` | Stopped | goes on |
| `startstop` | Stopped | `start` and `waitstop` in one, so no stop is missed between them |
| `step` | Stopped | one instruction, then Stopped; waits |
| `hang`, `nohang` | live | stop before the first instruction after the next exec; inherited by a fork |
| `startsyscall` | Stopped | goes on to the entry or the end of the next system call; waits |

A message in the wrong state fails with `process not stopped`. A wait can be interrupted by a note, as any sleep. While somebody waits for a
stop, a note stops the process before it is delivered, as in Plan 9; `start` then delivers it. If the debugger dies, the process stays
Stopped, and a `start` from the shell frees it.

### States

- **Stopped**: the process stops itself in `note::before_user`, the one place that every way to user mode goes through. So it holds no lock and is
  in no call. A process in user mode gets there at the next tick, within about 8 ms (120 Hz).
- **Asleep in a call**: a stop does **not** interrupt it. The mark waits, and the process stops when the call ends. A hung program is the main
  thing to look at, so `stop` and `waitstop` also return when the process is asleep with the mark set. Such a process is *still*: it runs
  no instruction of its own before it stops. Here we leave Plan 9, whose manual says that they wait for Stopped.
- **Broken**: after a fault, the process closes its files, gives its status to its parent, and then sleeps in the kernel with its memory, text and
  registers kept. Only `kill` wakes it, and it ends by the usual way. Its pid stays in `/proc`. When there are too many, the oldest is
  killed. The parent's `await` takes the status without freeing the slot.

### Locks, when the process is on another CPU

`procs` guards the state and `cpu`. Three rules:

1. **Registers and memory are read only from a process that is Stopped, Broken or Sleeping, and that no CPU has** (`cpu` is `None`). Else
   the read fails with `process is running`. Its frame is then at the top of its kernel stack, and no CPU has its space loaded.
   A process that has never been in user mode has no frame, and fails too.
2. **Each page is copied in one hold of `procs`**, into or from a buffer of the kernel, at most 4 KiB. The copy to the caller comes after the
   hold. So the process can neither run, nor end and lose its pages, during a copy. There is no count to give back, and no pin. The
   order `procs`, `as_roots`, `page_alloc` goes from left to right, but `as_roots` inside `procs` is new, and belongs in the audit.
3. **Writes need Stopped.** A page that is copied on write is made the process's own first, as `own_page` does, but for a space that isn't the
   caller's. The rule "only the process whose space it is changes the entries" gets this one exception, in the audit too.

What this means:

- Between two reads a sleeping process may go on. Only one that is Stopped or Broken gives a true picture. `stack` therefore stops, reads, and starts
  again, and only when it was not stopped before.
- `procs` is taken by every CPU (S-37). A 4 KiB copy is about the size of a pipe's under its own lock (8 KiB), but here all CPUs wait. Measure it with a dump
  of a large process while Doom runs. If it shows, go to a mark that keeps the scheduler from the process.
- `segment` and `fd` copy their data out in one hold each, and format after it.
- With M18, processes will share memory. Then a write to `mem` races with the others, and a breakpoint is hit by all. The brief of M18 must say who is stopped.

### Breakpoints and steps

- The debugger stops the process, reads the original instruction from `text`, and writes `brk` into `mem`.
- A write to a text page gives that process its own copy of **that page**, read and execute only. The shared `Text` is never written. The new page must
  go through the same cache work as `arch_pages_to_text`. A fork gives the child the shared text, so it has no breakpoints.
- To go on from a breakpoint: put the instruction back, `step`, write `brk` again, `start`. A process has one thread, so nothing runs past meanwhile.
- `step` sets SPSR.SS in the frame, and MDSCR_EL1.SS on the way out with interrupts masked. The next entry clears it. Each CPU clears its OS lock at start.
- The debugger must not step into a load-exclusive loop: it puts a breakpoint after the store-exclusive and runs to it.
- Hardware breakpoints and watchpoints: not in M17's first round. A `watchpt` file like Plan 9's can come later.

### Names

- Made by `xtask` on the host from the unstripped ELF: demangled, sorted by address, each with a 4-byte offset. Later the line table follows.
- **In the ELF, not beside it.** The loader reads only `PT_LOAD`, so a section costs no memory in a process. It can't be of another build. It grows the boot image by
  about 290 KB for the core, and the card by 430 KB more. A beside-file would be smaller to load, but can go stale, which gives wrong names without a sign.
- Inlined functions don't appear in a stack by names alone. With opt-level 1 that hides few; the line table shows the innermost place. A full list of inlined
  frames needs more of the DWARF, and is left for later.
- The unstripped ELFs stay on the host under `user/target`, for `gdb`.

### The debugger

A program `db` with few commands: `stack`, `regs`, `mem addr n`, `break name`, `delete`, `step`, `cont`, `kill`, `quit`. `stack` is a program of its own too, and
both use one library, `lib/debug`, that is tested on the host with made-up `/proc` files. It is a user of `/proc` only, so `snap` and a debugger over a
serial line can come later without a change of the kernel.

## 8. Subtasks, in order

Each is about a day of an agent's work or less.

| # | What | Done when |
|---|---|---|
| T1 | Frame pointers in all programs, C too; build unstripped, strip as a step of `xtask`; measure the cost | a check in `xtask` fails if a program's functions don't set x29; sizes and the time of the command checks before and after are in the task's notes |
| T2 | Table of names: format, writer in `xtask`, reader in `lib/debug` | host tests: names of each edge address; an ELF of the build gives the same names as `llvm-nm`; damaged tables give an error, never a panic |
| T3 | The walk at a fault, `/proc/crash`; panic by `brk` with message and place | self-test: a program that faults three calls deep, one that panics, one whose x29 is wild, one that overflows its stack; the addresses are right and the kernel lives |
| T4 | `stack` for crashes. **The first step ends here** | in QEMU and on the Pi, `selftest` crashes and `stack` prints the function names in order |
| T5 | `regs`, `mem`, `segment`, `text`, `fd` to read; the lock rules; audit updated; `stack <pid>` | `stack` of an `rc` asleep at its prompt has names; a stress of reads while the target forks, execs and ends on 4 CPUs finds no fault and no lost page |
| T6 | Stopped: `stop`, `start`, `waitstop`, `startstop`, `hang`; the read of `ctl` | a program in an endless loop is stopped, read and started, and its sum is right; stops race with kills, notes and exits in a stress |
| T7 | Broken, `/proc/broken`, `broke` | a crashed program's memory can be read after its parent went on; the fifth ends the oldest; the leak check of pages passes after `broke` |
| T8 | Writes to `mem` and `regs`; a private copy of a text page | a `brk` stops one of two processes of the same program; the other and a fork run on; pstate can't be set to EL1 |
| T9 | `step`, and `db` | a script sets a breakpoint by name, steps over it, and goes on, also with an atomic on the way; the same on the Pi |
| T10 | `startsyscall`, `syscall`, and `ratrace` | the trace of `cat` shows open, pread, pwrite and their results; the traced program ends as without it |
| T11 | Real times in `status` | a busy loop of 1 s shows 1 s of user time within a tick or two, on any CPU; `ps` shows it |
| T12 | The kernel's panics with names | frame pointers and a table (about 120 KB) in the kernel; a forced panic prints names, also with a broken stack |
| T13 | File and line in stacks | a panic in `selftest` gives the right line; the added size is noted |

T1 and T2 can be made side by side, and so can T10, T11 and T12 after T6. T5 and T6 change the lock order's table and must have one owner.
Not in this list: `snap`, watchpoints, a server for `gdb` on the host, inlined frames.

## 9. Decisions for the user

| # | Question | Recommendation |
|---|---|---|
| 1 | Frame pointers in all programs, always? | **Yes**, also in release builds. If T1 measures more than 3 %, look at it again |
| 2 | Names in each program, or beside it on the card? | **In it.** About 11 % more file. Doom's image doesn't matter here |
| 3 | Keep Broken processes by default? | **Yes, at most 4**, none above 64 MiB. `/proc/broken` changes it; the automatic checks set 0 where they look for leaks |
| 4 | Should a crash print its stack by itself? | **No**: the shell says the status as now, and `stack` shows the rest. A print would run over the desktop |
| 5 | Lines (T13) in every program, 15 to 23 % more? | **Decide after T4.** For panics the place is in the message already |
| 6 | A stop that also returns for a process asleep in a call, unlike Plan 9? | **Yes**: hung programs are half of why M17 exists |
| 7 | A small `db`, or something like acid? | **Small `db`** |
| 8 | May anybody debug any process until M20? | **Yes**, as with `kill` and `note` today. M20 then puts an owner on these files |

## 10. Not verified

- Everything marked above. The Arm facts marked so must be read in the Arm ARM (DDI 0487) before T3 and T9: ELR and ESR after `brk`, the class of a step, and what
  an `eret` does with SPSR.SS when an interrupt comes first.
- man.9front.org and man.cat-v.org refused our requests, so 9front's own pages were not read there. What `startsyscall` does exactly comes from nowhere we can cite:
  the message above is **our** definition. Search summaries also quoted some of 9front's and Linux's source. The one fact that came from there was taken out: the bound on Broken processes is ours.
- Whether the Pi's firmware leaves the OS lock set, and whether QEMU models it. T9 clears it in any case.
- The time a copy of 4 KiB under `procs` takes, and the cost of frame pointers in time, on the Pi.
