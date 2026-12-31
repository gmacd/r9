# Debugging user programs: what others do, and a design for r9

Taken on 2026-12-30 for M17 from manuals, papers, specifications and articles, in our own words. No
source code of a kernel or a debugger was opened for that. Each fact has the page where it was read. Later the same day the
parts about Plan 9 were checked against the trees of Plan 9 and 9front, their sources too; the next section says what came of it. Marks:

- **unverified**: from memory. Check it before a brief relies on it.
- **search**: read only in a search engine's summary of the page, not on the page.
- **measured**: found here on 2026-12-30, with the toolchain of the tree. Section 5 says how.
- **r9**: what we choose, or what the tree does today.
- **corrected**: was wrong or open before the check against Plan 9 and 9front.

## Checked against Plan 9 and 9front, 2026-12-30

For the work now under way, first:

- **T1, no change.** Plan 9 has no frame pointers: its own compiler gives each function a frame of fixed size and writes the size into the symbol
  table. LLVM's frames give us no such number, so frame pointers stay right.
- **T2, one more test.** Plan 9 shows a bare address when the nearest name is more than 4096 bytes below it. Our table must know where the
  last function ends too, so that an address behind the text, or in a gap that the writer knows of, gets no name instead of a wrong one.
- **T3, two additions.** (a) A note handler starts with x29 = 0, so a fault in a handler shows the handler alone. acid has a command of its own for the
  code that the note interrupted. Our kernel keeps that context, so the record gets it as a second chain. (b) A `brk` with another number than the
  panic's is an ordinary fault with the reason `breakpoint`, until T8.
- **T3, settled in part.** 9front on arm64 takes class 0x3c as `brk` and 0x32 as a step from user mode, and its debuggers use the pc of a `brk`
  without a correction, so ELR is the address of the `brk`. The 16-bit number is in bits 0 to 15 of ESR (section 5).

Changed in the design:

| Subtask | Change | Because |
|---|---|---|
| T6 | `start` also takes back a stop that is still pending | A sleeping process is *still* but not Stopped, so `stack` could not have undone its own stop |
| T6 | One waiter at a time; a second gets `in use`. An interrupted wait leaves the stop pending | So in both systems, and simple |
| T7 | All Broken processes end when memory or process slots run out | Both systems free them when memory is short. We have 64 slots |
| T7 | `stop` and `waitstop` return at once for a Broken one; it takes no notes | So in both |
| T8 | A `brk` stops a process only while a debugger waits for it; else it is a crash | So in both. A program whose debugger is gone must not hang for ever |
| T10 | `startsyscall` holds for one stop; a fork hands it to the child | So in both, and `ratrace` follows children by it |

Nothing found speaks against decision 67. Four Broken processes is the number in both systems too. That our `stop` returns for a process asleep in a call
differs from both, as the decision says; they can afford to wait because their `mem` and `regs` can be read without any stop.

Files read, in both trees unless noted. `sys/man`: 1/acid, 1/db, 1/kill, 1/ps, 1/ratrace, 1/stop (9front), 2/debugger, 2/mach, 2/notify, 2/symbol, 3/proc, 4/snap, 6/a.out,
6/snap; of db, mach, ps and symbol only parts. `sys/doc`: acid.ms, in parts. `sys/src/9/port`: devproc.c, proc.c, sysproc.c, segment.c, in parts; in 9front also fault.c,
syscallfmt.c, devswap.c; in Plan 9 also swap.c. 9front only: `sys/src/9/arm64/trap.c`, `sys/src/9/pc/devarch.c` (watchpoints), `sys/src/9/cycv/main.c`,
`sys/src/libmach/7db.c`, `sys/src/cmd/ratrace.c` (compared with Plan 9's), `sys/src/cmd/acid/proc.c`, `sys/src/cmd/db/trcrun.c`, `sys/lib/acid/port`, `rc/bin/broke`.
Single lines found by search, not read as files: `sys/src/9/pc/trap.c`, `sys/src/9/port/portclock.c`, `pgrp.c`, `qio.c`, `portdat.h`.

## 1. Plan 9 and 9front

proc(3) of both trees. The manual leaves much open, and is wrong in places; what is marked *source* was learned from the kernels.

- `mem`: the offset is a virtual address. The manual says that a transfer goes up to the end of the segment. **Corrected** (source): in Plan 9 one call stops at the
  end of a page; in 9front it goes to the end of the segment. A write needs the process Stopped. Kernel memory can be read there too, by the owner of the machine.
- `regs`, `fpregs`: binary, machine-dependent. `kregs` is read only. A write changes only the harmless bits of the processor state. **Corrected** (source): the
  kernels don't ask for Stopped at a write of registers, though acid's manual says so. Ours does.
- `segment`: a line for each segment: type, flags, start, end, reference count.
- `fd`: the current directory, then a line for each open file: number, mode, type, device, qid, iounit, offset, name.
- `text`: stands for the file the process runs, so that a debugger can get at its symbols.
- `syscall` (source, and ratrace(1)): the text of the last traced call; empty when there is none. proc(3) doesn't list it.
- A read of `ctl` gives the pid in 9front, and nothing useful in Plan 9 (source). **Corrected**: we had found nothing.

**The messages of `ctl`**, the same in both unless noted:

- `stop`: marks the process and blocks the writer until it is Stopped or has ended. The process stops itself on its way back to user mode.
- `waitstop`: only the wait. `start`: fails unless Stopped. `startstop`: fails unless Stopped; goes on, and waits.
- **Corrected** (source): the manual says of every message that ends in `stop` that a note stops the process instead of being delivered. Only `startstop` does that. A
  process under `waitstop` takes its notes as usual. acid's manual says that `startstop` stops at system calls too; it doesn't.
- A stop lasts until `start`, and the mark is used up by it. There is one mark, so a later message replaces an earlier one.
- One process can wait for a given target; a second gets an error (source). If the wait is interrupted the mark stays. No message takes it back.
- `startsyscall`: fails unless Stopped. Goes on, and waits until the process is at the entry of its next system call, before anything of it is done. The next
  `startsyscall` runs the call and stops at its end, with the result in `syscall`. Notes don't stop it. A child forked meanwhile starts with the mark, so it stops at its own
  first call. **Settled**: this was unverified. proc(3) doesn't have it in either tree.
- `hang`: stop after each exec, before the first instruction, until `nohang`. A fork and an exec keep it.
- `kill`: the process ends when it next crosses between user and kernel. A sleep that can be interrupted ends; one that is Stopped is started to die; a Broken one is freed.
- `trace`, with nothing to toggle, or 0 or 1: events of the **scheduler** go to `/proc/trace`, binary. It has nothing to do with system calls. `event` adds one by hand.
- `close n`, `closefiles`, `private` (nobody reads the memory; inherited by a fork, cleared by an exec), `noswap`, `profile`, `pri`, `fixedpri`, `wired`, and those for real-time processes.

**A process asleep in a call.** `stop` doesn't disturb it: the mark waits, and so does the debugger, for as long as the call lasts. acid prints "Waiting..." meanwhile.
But `mem` and `regs` can be read in any state, without a stop, so the stack of a hung program can be had at once. 9front's `interrupt` makes the call fail, if somebody wants it to end.

**Why reads are safe there** (source). Registers are copied as they are, without a lock; of a running process they are those of its last entry to the kernel. Memory: Plan 9 keeps the page
from being taken while it copies, at most a page at a time. 9front takes a reference to the segment, which then outlives even the end of the process, and has a process of the
kernel map the segment and copy, so that faults and missing pages are handled as for anybody. In neither does the target stand still; only Stopped gives a true picture.

**Notes and breakpoints.** A breakpoint is a note, `sys: breakpoint`. Under `startstop` it stops the process. The debugger then reads `note`, which says why it stopped
**and takes the note away**; else it would be delivered at `start` and end the program. With no debugger waiting, a breakpoint is a fatal error like any.

**Watchpoints** (9front only). `watchpt` has lines of `type address length`, the type of `r`, `w`, `x` and `-`. A write at offset 0 replaces the list, at another offset adds to it; opening with
truncation clears it. A write is taken whole or not at all. A hit is the note `sys: watchpoint` with the numbers of the lines. Only PCs have it, by the four debug registers, which move with the process. Most
other machines refuse a line; arm64 accepts it and **does nothing**, which we must not copy. acid sets each one in every process it looks at.

**What 9front changed**: watchpoints; `interrupt` and `nointerrupt`, which unlike a note stay pending until a call would block; reads of any length; `kfpregs` and `notefpregs`, since a note
handler may use floating point; `noswap` is inherited; `ratrace` can join a running process, as it begins with `stop`, and prints from several processes without mixing lines.
The manuals give no reasons; those here are ours.

The rest:

- **Broken**: a process that dies of an error the system caught may linger for a debugger, and holds its memory. `broke` prints the commands that end such processes (kill(1)).
  **Corrected** (source): at most **4** are kept, and a fifth frees the oldest. All are freed when memory is short, in 9front also when the kernel finds no process slot for itself. Only errors
  such as a fault or a breakpoint leave one, never a kill, an ordinary note or `exits`. The files are closed and **the parent gets the status first**; memory and registers stay. `stop` and
  `waitstop` return at once for one, and notes to it are refused. Its children leave no records, as if it had ended.
- **A message at the end** (source): the kernel writes a line with the reason and the pc to descriptor 2 of a process that dies of an error.
- **acid** (acid(1), acid.ms): a small language. Symbols are variables, `*` reads memory and `@` reads the text file. A breakpoint is an instruction written into `mem`; the
  original is read from the text file, so it need not be kept. No machine steps by hardware: a step puts breakpoints on all instructions that may
  come next. A write to text gives the process a text segment of its own, so others don't hit the breakpoint. **Corrected** (source): the manual says that a fork keeps breakpoints, but
  the child gets clean text from the file, also one that shares memory. The authors' own complaints (9p.io/sys/doc/acidpaper.html): one must learn a language, there is too much to type, and names collide.
- **db** (db(1)): terse commands: `$c` stack, `$r` registers, `:b` breakpoint, `:s` step.
- **Names** (a.out(6), symbol(2), debugger(2)): in the program's file: a table of names with addresses, one from addresses to lines, and the frame size of each function. A leaf function has a mark of its own, which says
  that the return address is still in the link register. A stack ends at `main` or after 40 levels. A name further than 4096 bytes below an address isn't used. For a stripped program acid takes the
  process and, beside it, a file that has the names.
- **snap** and **snapfs** (snap(4), snap(6)): a snapshot is a text header and the contents of
  the same `/proc` files, with zero and repeated pages left out. `snapfs` serves it as a `/proc`, so each debugger
  works on it unchanged.
- **ratrace** (ratrace(1)): the kernel makes the text: pid, name, call, pc, arguments with the first 32 bytes of data, then the
  result, the error string, and the start and stop in nanoseconds. It finds the pid of a child in the result of the fork, and follows it.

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

- **BRK** always traps and can't be masked. ELR is then the address of the BRK itself, and its exception class is 0x3c (9front's arm64 port works so).
  The class is 0b111100 for a `brk` in AArch64 state. Its ISS has the instruction's number in bits 15 to 0, as the field *Comment*; bits 24 to 16 are zero.
  Read in Arm's description of ESR_EL1, release 2026-03 of the A-profile system registers, which the register pages of DDI 0487 are made from:
  "ISS encoding for an exception from execution of a Breakpoint instruction". Arm's own page (developer.arm.com, DDI 0601) could not be fetched, so
  this was Arm's file as kept at kib.kiev.ua/x86docs/ARM/XML/2026-09/SysReg_xml_A_profile_2026-03_96-2026-03_rel/xhtml/AArch64-esr_el1.html.
- **Step**: set MDSCR_EL1.SS and SPSR_EL1.SS, and `eret`: one instruction runs, and then EL1 is entered. It needs the OS lock
  clear. The A76 sets that lock at a cold reset (C1.3.2), and nothing in r9 touches it or MDSCR_EL1. The class of the exception from user mode is
  0x32 (9front's list of classes; 9front itself never steps by hardware). SS is bit 0 of MDSCR_EL1 and bit 21 of SPSR_EL1 (read in Arm's register descriptions of 2026-03, as above).
- **What a step does**, read in the Arm ARM, DDI 0487 issue C.a, D2.12 (www.cs.princeton.edu/courses/archive/spr19/cos217/reading/ArmArchitectureReferenceManual.pdf, Arm's text as kept for a course;
  a later issue could not be fetched):
  - An `eret` takes SS from SPSR_EL1 only if MDSCR_EL1.SS is 1 by then, the OS lock is clear, and debug exceptions go to EL1. Else it is 0 (D2.12.4). MDSCR_EL1 must be followed by an `isb` for that (D2.12.10).
  - With SS 1, the instruction runs, and then comes the step exception. With SS 0 the step exception comes at once, and no instruction runs (D2.12.7).
  - **The saved SPSR_EL1.SS tells whether the instruction was done** (table D2-25): 1 for an interrupt that came before it and for a fault of its own, whose return address is the instruction; 0 after an `svc`. An interrupt after it finds SS 0 already.
    So the frame can go back as it is, whatever came first.
  - The step exception comes before all other synchronous ones. Against an interrupt that is pending no order is defined. ELR is the instruction that has not run. The class is 0x32; ISS bit 24 says that bit 6 is valid, and bit 6 that the instruction was a load-exclusive.
  - The monitors are cleared by each step, so the store-exclusive after a stepped load-exclusive fails.
  - A cold reset sets the OS lock (D1.9).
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
| Broken, at most 4, freed when memory is short | Plan 9, Fuchsia | A crash that is hard to repeat can be looked at |
| A short record of each crash, always | QNX `-b`, Hubris | Costs almost nothing, needs no debugger, and outlives the process |
| The parent hears of the end at once | Plan 9, Hubris | A shell must not hang on a broken child |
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
6. A `brk` with any other number is a fault with the reason `breakpoint`. From T8 on it stops the process instead, if a debugger waits for it.

This needs no change of process states and no reads across CPUs.

**The walk.** Start with the pc, then take records from x29. Stop at 0, at 32 frames, at an address that isn't a multiple of 8, that isn't
in the stack segment, or that isn't above the last. Every read may fail; then the walk ends. A function that faulted before it set
x29 hides its caller, so x30 is recorded too, and shown as "perhaps" when it isn't the first return address. Look
a return address up as address - 4: a call that never returns may be the last instruction of its function.

**In a note handler.** The handler starts with x29 = 0, so the chain ends in it. When one runs at the fault, the record goes on with a line `in note`, and then `pc`, `lr` and `at` lines
of the context that the note interrupted, which the kernel keeps. Both chains together have at most 32 frames.

**The kernel's own panics**, as built in T12. After the message the kernel prints `stack:` and a line for each function, by the same table and in the same form as `stack` does.

- Only functions that call others have records (decision 92), so the caller of a leaf that faults is `perhaps`.
- `xtask dist` checks the records, makes the table, and puts it into a section `.r9.names` behind the constants. The linker script keeps at least 384 KiB for it; the table
  is 245 KB today. A longer one ends the build with an error. The kernel checks its sum before it uses it; without it there are addresses only.
- A record is read only if it is in a kernel stack, aligned, and its page is mapped, which the kernel asks the MMU with `at s1e1r`. In one stack each must be above the last. At most 32.
- `trap_entry` points x29 to the x29 and x30 that it saves, so an interrupt is in the chain. A line `in an exception, which interrupted` comes before the pc that it interrupted.
- The stack is printed after the devices are stopped. A second panic on the way there prints its message, no stack, and stops.
- Not there: the stacks of the other CPUs, and names before the MMU is on.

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
| `ctl` | the pid, then why it is stopped, on one line: `stop`, `hang`, `breakpoint`, `step`, `syscall`, `syscall done`, `note <text>`, `broken <why>` | the messages below |
| `/proc/crash` (in the root) | the last 8 crashes | `clear` |
| `/proc/broken` (in the root) | how many Broken processes are kept at most | a number, 0 to 8 |

What the table leaves open, settled for T5 (proc(3) and dup(3) in the manuals, and our own code):

- **Offsets.** `mem` takes the offset as the address. A read ends early at the end of the segment, and at a page that can't be read any more because the process went on; when that is so at
  the first byte it fails. An address in no segment gives `bad address`, and so does the memory of a device, whose reads may change it and are slow. The other files are made
  anew at each read, and give what is at the offset. So a line may be cut in two when the process changes between two reads; one read with room for all has one state, but for `mem`.
- **`segment`.** The type (`Text`, `Data`, `Bss`, `Stack`, `Shared`), 6 wide; `R` or a blank; start and end, 16 hex digits each; the count, 4 wide; a space between
  each and the next. The program's own come first and then the attached. Text and shared memory have a count of the holders: for text the processes that run it and loads
  under way, for shared memory the processes and the open files that keep it. All else is the process's own and has 1, also when pages are still to be copied after a fork. An empty `Bss` is listed.
- **`fd`.** The name of the current directory; then for each descriptor its number, `r`, `w` or `rw`, the letter of the device, the number of the tree in it, the qid as `(path version type)` with path and type in hex, the
  I/O unit, the offset, the number of the connection that the file is mounted by, or 0, and the name. That number is ours: files of one server have the same, by whatever mount, and no server can choose it. It stands before the name, which may have blanks. The I/O unit is 8192 for all, as no call of ours moves more. A process that is ending, or one of the kernel, has an empty file.
- **`text`.** The file that the last exec opened, kept open for as long as a process runs it. For a script that is the interpreter, whose names go with the memory. A file that was
  removed or replaced meanwhile is still the one that runs; one that was written in place shows the new bytes. It costs no message at an exec, but one descriptor of its server for each program that runs. It is closed
  where the current directory is, after the descriptors. The programs that the kernel starts at boot come from its archive and have none: `process has no text`.
- **`regs`.** pstate is SPSR_EL1 of the frame, sp is SP_EL0. The registers are as at the entry to the kernel: in a call x0 to x5 and x8 are its arguments and number.

The read of `ctl` is ours. 9front gives the pid there, so ours begins with it, and a program that wants the number still finds it. Plan 9's debugger learns the
reason from `note` instead, and must take the note away; with ours a breakpoint is no note, and nothing need be taken. A record of `/proc/crash`, with a blank line after each:

```
crash 57 rc
why fault: data abort at 0x0 pc 0x1a2c4 status 0x6
text /bin/rc
file M 3 0x1f 7
pc 0x1a2c4
lr 0x1b010
at 0x1b010
at 0x10a40
```

As built in T3: the oldest crash comes first. `text` is the path that the exec used, in the name space of the process that crashed. A process that no exec
started, such as init, has no `text` line. For a script the first line has the script's name and `text` its interpreter. C's `abort` ends with the status
`panic` too, where it had `abort` before.

As built in T4: the line `file` says which file ran, by the type and number of its device and its qid's path and version, each as the file's `stat` has it. The kernel takes the version
before the exec reads anything. A device that has no version, or a server that gives 0, has no such line. `stack` prints names only if the file at `text`, in its own name space, has the
same four now, and reads no other file. So one that waits, as `/dev/cons` bound there, is not even opened. What this can't tell:

- A server that gives a path to a new file again, or changes a file without a new version. `ramfs` and `diskfs` do neither, short of 2^32 changes or uses of an inode.
- A file that is the same but seems another: written again with the same bytes, or reached by another mount, as after a restart of its server. Then there are only addresses.
- A server that no longer answers: the `stat` waits as the `open` would, until ^C.

A return address that doesn't come after a `bl` or `blr` in the right file means a damaged stack. It is printed as a number, and a line says so. About every tenth instruction is a call, so
a wrong address can pass for a right one. `perhaps` is left out when x30 leads into the function of the pc; a direct recursion that faults on its way in is so shown one level short.

### The messages of `ctl`

| Message | In state | Does |
|---|---|---|
| `kill` | any | as today; also ends a Stopped or Broken process |
| `stop` | live | asks for a stop and waits, as `waitstop` |
| `waitstop` | live | waits until the process is still (below); fails with `process does not exist` if it ended |
| `start` | Stopped, or with a stop pending | goes on; a pending stop is taken back |
| `startstop` | Stopped | `start` and `waitstop` in one, so no stop is missed between them |
| `step` | Stopped | one instruction, then Stopped; waits |
| `hang`, `nohang` | live | stop before the first instruction after the next exec; inherited by a fork |
| `startsyscall` | Stopped | goes on to the entry of the next system call, or, from an entry, to the end of that call; waits. For one stop only. Notes don't stop it. A child forked meanwhile begins with it |

A message in the wrong state fails with `process not stopped`. A wait can be interrupted by a note, as any sleep. While somebody waits for a
stop, a note stops the process before it is delivered, as Plan 9's manual has it for all waits (its kernel does it for `startstop` only); `start` then delivers it. A system call never
stops it, except under `startsyscall`. One process at a time can wait for a target; a second gets `in use`. An interrupted `stop` leaves the stop pending, and an interrupted `startstop` asks for one, so that a program with breakpoints doesn't run on alone. If the debugger dies, the process stays
Stopped, and a `start` from the shell frees it.

What that leaves open, settled for T6:

- **`start` while another waits.** It ends the other's wait with `process not stopped`, whether the stop was pending or had just come. Else the other would wait for a stop that is over.
  A waiter is told what became of its wait when that happens, and doesn't look at the target later.
- **`stop` for one that is Stopped** returns at once, and leaves no mark. `stop`, `waitstop` and `startstop` that fail with `in use` have done nothing.
- **A note under a wait.** After `start` or `startstop` that one note is delivered, though somebody waits. The next note stops the process again. A note that the handler caused itself, and a kill, end the process without a stop.
- **`stop` to oneself** is taken: the call returns, and the process is Stopped on its way back to the program. `waitstop` to oneself waits until a note.
- **`hang`.** The registers must be there at the stop, but an exec used to enter its program with no frame. It now writes the program's first registers over the frame of its own call, and goes back through that.
  So any stop that is pending at an exec comes before the first instruction, too.
- **A process that has not run yet** (a fork's child, a program of the boot) has no frame, so it can't stop before its first instruction. It enters its program and stops at its next interrupt or call.
- **`startsyscall`** (T10). At the entry the process has begun nothing, and a `kill` there keeps the call from being done. The call goes with the arguments that it came with, whatever is written to `regs`. `start`, `startstop` or `step` from there runs the call without a stop at its end; `step` then does one instruction more. The mark is for one stop of any kind. A child has it if the parent's fork is traced, and shows as `pending` until its first call.
- **`syscall`** is made from the record when it is read, with the memory as it is then. A traced exec has its path at the entry only. When the process isn't traced, or its program goes on, it is empty.
- **The read of `ctl`** gives the pid, then a blank and the reason when there is one, and a newline. A stop that is pending shows as `pending`, so that `stack` can tell whether somebody else asked. Of a note, the text up to the first newline.
- **`status`** says `Stopped`. **Kernel processes** refuse all these messages, as `kill`: `permission denied`.
- **Who may write.** Anybody, as with `kill`; `ctl` opens to read, to write, or both.
- **A stopped file server** holds its clients, and a kill of a client doesn't end that. `start` or `kill` the server. A debugger must not use files of the server it has stopped.

### States

- **Stopped**: the process stops itself in `note::before_user`, the one place that every way to user mode goes through. So it holds no lock and is
  in no call. A process in user mode gets there at the next tick, within about 8 ms (120 Hz).
- **Asleep in a call**: a stop does **not** interrupt it. The mark waits, and the process stops when the call ends. A hung program is the main
  thing to look at, so `stop` and `waitstop` also return when the process is asleep with the mark set. Such a process is *still*: it runs
  no instruction of its own before it stops. Here we leave Plan 9, where they wait until the call ends. Plan 9 allows reads in any state and so doesn't need this; our reads need
  a process that is still.
- **Broken**: after a fault, the process closes its files, gives its status to its parent, and stays with its memory, text and
  registers. Only a fault leaves one, never a kill or a note. Its pid stays in `/proc`, and `fd` is empty. When there are too many, the oldest is
  ended. **When there is no page or no process slot left, all are ended**, and the request is tried once more. `stop` and `waitstop` return at once for it, notes to it are refused, and its children are those of a
  process that has ended. The parent's `await` takes the status without freeing the slot. **As built** (T7, decision 75): it never runs again, and whoever ends it frees it at once. It also closes the file of its program and lets go of attached memory, so
  `text` fails and its end waits for nobody. The read of `ctl` gives `broken` and the reason.

### Locks, when the process is on another CPU

`procs` guards the state and `cpu`. Three rules:

1. **Registers and memory are read only from a process that is Stopped, Broken or Sleeping, and that no CPU has** (`cpu` is `None`). Else
   the read fails with `process is running`. Its frame is then at the top of its kernel stack, and no CPU has its space loaded.
   A process that has never been in user mode has no frame, and fails too, with `process has no registers`. **Corrected** (T5): for the child
   of a fork the frame was not at the top, since its way to user mode left the kernel stack as deep as it was. It now starts at the top, as after an exec.
2. **Each page is copied in one hold of `procs`**, into or from a buffer of the kernel, at most 4 KiB. The copy to the caller comes after the
   hold. So the process can neither run, nor end and lose its pages, during a copy. There is no count to give back, and no pin. The
   order `procs`, `as_roots`, `page_alloc` goes from left to right, but `as_roots` inside `procs` is new, and belongs in the audit.
3. **Writes need Stopped.** A page that is copied on write is made the process's own first, as `own_page` does, but for a space that isn't the
   caller's. The rule "only the process whose space it is changes the entries" gets this one exception, in the audit too.

What this means:

- Between two reads a sleeping process may go on. Only one that is Stopped or Broken gives a true picture. `stack` therefore stops, reads, and starts
  again, and only when it was not stopped before.
- `procs` is taken by every CPU (S-37). A 4 KiB copy is about the size of a pipe's under its own lock (8 KiB), but here all CPUs wait. Measure it with a dump
  of a large process while Doom runs. If it shows, wait for M18: its `Space` is counted, so a reader can hold a reference and copy without `procs`, as 9front does with a segment.
- `segment` and `fd` copy their data out in one hold each, and format after it.
- With M18, processes will share memory. Then a write to `mem` races with the others, and a breakpoint is hit by all.
  In Plan 9 it is not: there each process has text of its own once it is written, even when it shares the rest. The brief of M18 must say who is stopped.

### Breakpoints and steps

- The debugger stops the process, reads the original instruction from `text`, and writes `brk` into `mem`.
- A write to a text page gives that process its own copy of **that page**, read and execute only. The shared `Text` is never written. The new page must
  go through the same cache work as `arch_pages_to_text`. A fork gives the child the shared text, so it has no breakpoints, as in Plan 9.
- A `brk` that isn't the panic's stops the process if somebody waits for it (`startstop`, `waitstop`, `step`). Else it is a fault, with a record and a Broken process. So a debugger uses `startstop`, not `start`
  and then `waitstop`.
- To go on from a breakpoint: put the instruction back, `step`, write `brk` again, `start`. A process has one thread, so nothing runs past meanwhile.
- `step` sets SPSR.SS in the frame, and MDSCR_EL1.SS on the way out with interrupts masked. The next entry clears it. Each CPU clears its OS lock at start.
- The debugger must not step into a load-exclusive loop: it puts a breakpoint after the store-exclusive and runs to it.
- Hardware breakpoints and watchpoints: not in M17's first round. A `watchpt` file like 9front's can come later; until then there is no such file, rather than one that does nothing.

What that leaves open, settled for T8:

- **Which state.** All writes need Stopped, else `process not stopped`, also for a process asleep in a call: its call may be reading the memory or about to set x0. A Broken one isn't written either, since it never runs again.
- **`regs`** takes exactly 272 bytes at offset 0, else `bad argument`. All words are taken as they are, but for pstate, of which N, Z, C and V are taken and the rest stays. So what was read can be written back. A pc or sp
  that is no use gives a fault of the program, not of the kernel.
- **`fpregs`** is read as `regs` is, of any process that is still, and written whole. The kernel saves these registers at each switch, so they are in the process's slot.
- **`mem`.** Each page is written in one hold. A write ends early where a read does, and says how much it wrote. The memory of a device gives `bad address`, a page that is never written and isn't text `permission denied`. Shared memory is written for all who have it.
  When no page is left for a copy, the Broken ones are ended and the write is tried again, as for a program's own write.
- **A text page** is copied at the first write to it. The copy belongs to the space, so it goes with it, and a second write finds it. A fork leaves it out and maps the shared text, as it does today. An exec replaces the space. Each write to it cleans the
  data cache and drops the instruction caches of all CPUs, as a load does.
- **A `brk`** also stops a process that has a stop pending, when the one that asked was interrupted. The reason is `breakpoint` then, and the pending stop is used up. The pc is at the `brk`: with `start` alone the process hits it again.
- **The panic's `brk`** never stops: it is an end that the program chose, and it leaves a record.
- **For T9:** a process that is asleep in a call can't be written, so `db` can set a breakpoint in it only when the call has returned. `db` keeps those that are wanted and writes them at the next stop, and says so.

Settled for T9, with what the Arm ARM says (section 5):

- **`step`** is `startstop` for one instruction, with the same waiter and the same errors. The reason is `step` when the instruction was done. When a note is due, it stops with `note`. Nothing was run then, unless the note came in the call that is stepped or right after the instruction, which the pc tells. The next `step` delivers the note and stops at the first instruction of the handler.
- **A system call** under `step` runs whole, and the process stops after it. If it sleeps, `step` waits for as long, as `startstop` does. An interrupt of the wait asks for a stop. An `exec` stops before the first instruction of the new program; a fork's child doesn't step.
- **An interrupt** may come before the instruction or after it. `step` sets SS in the frame once, and nobody else touches it: each way out goes on where the last one was cut off. The slot has a mark that a step is under way, until the step exception, an `svc` that is done, or another stop.
- **`MDSCR_EL1` belongs to a CPU**, so it is set for each way out of a process that has the mark, with an `isb` before the `eret`, and cleared at its next entry, before anything else can be scheduled. Interrupts are masked between.
- **At the start** each CPU clears its OS lock and, where it comes from EL2, has debug exceptions go to EL1 (MDCR_EL2.TDE 0), whose value after a reset may be anything.
- **`db`** is a user of `/proc` only. `db <pid>` stops a process and takes it; `db <program> [arguments]` starts one with `hang`. Commands come from the standard input a line at a time, so a script can drive it. An address is a number in hex, a name, or a name `+` a number.
- **Its breakpoints** are in the program only while it runs: they are taken out at each stop, so `mem` and `stack` show the real instructions, and a `db` that is killed at its prompt leaves none behind.
  `cont` from a breakpoint steps once with none in, then puts all in and goes on. `quit` takes them out and starts the process.
  They can't be taken out of a process that is asleep in a call when the wait is interrupted. Then `mem` shows the instructions in their place, and the next `cont`, `step` or `quit` waits for the call. One whose instruction isn't as it was, as after an exec, is left alone.
- **An atomic on the way.** Before a `step`, `db` looks at the instruction. At a load-exclusive it looks for the store-exclusive in the next 16 instructions, puts a breakpoint behind it and behind each branch that leaves the sequence, and runs to one of them. If it finds none, it says so and doesn't step.

### Names

- Made by `xtask` on the host from the unstripped ELF: demangled, sorted by address, each with a 4-byte offset. Later the line table follows.
- **In the ELF, not beside it.** The loader reads only `PT_LOAD`, so a section costs no memory in a process. It can't be of another build. It grows the boot image by
  about 290 KB for the core, and the card by 430 KB more. A beside-file would be smaller to load, but can go stale, which gives wrong names without a sign.
- Inlined functions don't appear in a stack by names alone. With opt-level 1 that hides few; the lines of T13 show the place in the function that is named. A full list of inlined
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
| T2 | Table of names: format, writer in `xtask`, reader in `lib/debug` | host tests: names of each edge address; an address before the first or behind the last function has none; an ELF of the build gives the same names as `llvm-nm`; damaged tables give an error, never a panic |
| T3 | The walk at a fault, `/proc/crash`; panic by `brk` with message and place | self-test: a program that faults three calls deep, one that panics, one whose x29 is wild, one that overflows its stack, one that faults in a note handler, one with a stray `brk`; the addresses are right and the kernel lives |
| T4 | `stack` for crashes. **The first step ends here** | in QEMU and on the Pi, `selftest` crashes and `stack` prints the function names in order |
| T5 | `regs`, `mem`, `segment`, `text`, `fd` to read; the lock rules; audit updated; `stack <pid>` | `stack` of an `rc` asleep at its prompt has names; a stress of reads while the target forks, execs and ends on 4 CPUs finds no fault and no lost page |
| T6 | Stopped: `stop`, `start`, `waitstop`, `startstop`, `hang`; the read of `ctl` | a program in an endless loop is stopped, read and started, and its sum is right; a pending stop is taken back by `start`; a second waiter gets `in use`; stops race with kills, notes and exits in a stress |
| T7 | Broken, `/proc/broken`, `broke` | a crashed program's memory can be read after its parent went on; the fifth ends the oldest; a fork with no slot left ends them all and succeeds; the leak check of pages passes after `broke` |
| T8 | Writes to `mem` and `regs`; a private copy of a text page | a `brk` stops one of two processes of the same program; the other and a fork run on; without a waiter the `brk` is a crash; pstate can't be set to EL1 |
| T9 | `step`, and `db` | a script sets a breakpoint by name, steps over it, and goes on, also with an atomic on the way; the same on the Pi |
| T10 | `startsyscall`, `syscall`, and `ratrace` | the trace of `cat` shows open, pread, pwrite and their results; a child is followed; the traced program ends as without it |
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
| 3 | Keep Broken processes by default? | **Yes, at most 4**, as Plan 9 and 9front, none above 64 MiB. `/proc/broken` changes it; the automatic checks set 0 where they look for leaks |
| 4 | Should a crash print its stack by itself? | **No**: the shell says the status as now, and `stack` shows the rest. A print would run over the desktop |
| 5 | Lines (T13) in every program, 15 to 23 % more? | **Decided on 2026-12-30: for calls only, about 6 % (decision 76), and done: 1.5 % (`checkpoints/M17-T13.md`).** For panics the place is in the message already |
| 6 | A stop that also returns for a process asleep in a call, unlike Plan 9? | **Yes**: hung programs are half of why M17 exists |
| 7 | A small `db`, or something like acid? | **Small `db`** |
| 8 | May anybody debug any process until M20? | **Yes**, as with `kill` and `note` today. M20 then puts an owner on these files |

## 10. Not verified

- Everything marked above.
- Why 9front made its changes: neither its manuals nor the files read say so.
- That the kernel's kept context of a note can be walked as T3 now says: seen in the comments of `note.rs`, not tried.
- Whether the Pi's firmware leaves the OS lock set, and whether QEMU models it. T9 clears it in any case.
- The time a copy of 4 KiB under `procs` takes, and the cost of frame pointers in time, on the Pi.

## 11. Times

For T11. Read: the manual pages wait(2), proc(3), cons(3) and ps(1), of Plan 9 on 9p.io, and wait(2), proc(3) and ps(1) in 9front's `sys/man`. **No source was read**, so how those kernels
measure is not said here; r9's way is decision 72.

- A process has six times, in milliseconds: in user mode, in system calls, and real; and the same three for its children that have ended, with their descendants.
- `status` shows them in that order after the state, 11 characters wide each. The manual doesn't say there which is which; cons(3) does.
- What `await` gives is text: the pid, the user, system and real time, and the exit string, which can be split as a command line is, so an empty one is a pair of quotes. The user time
  has the descendants of the child in it. For the system time the page doesn't say so in the text, but the comment at the structure says it of all three.
- A message that is too long for the buffer is cut in Plan 9, and the rest is lost.
- `ps` shows the user and the system time after the pid, and with `-r` the real time before them. The form of the numbers is not stated; minutes and seconds are r9's choice.
- Open in the manual, and decided for r9: the real time of the children is the sum of those of the children alone, and in a wait message it is the child's own.
