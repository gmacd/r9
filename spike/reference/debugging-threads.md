# A debugger and processes that share a memory

For M18, "db and threads". Written 2026-12-31, in our own words. `debugging.md` has the rest of `db`; `shared-memory.md` has the ends (7.3).

**Read** in Plan 9: `sys/man/1/acid` and `1/db`, in parts; `sys/lib/acid/port` and `thread`; `sys/src/cmd/acid/proc.c`; `sys/src/cmd/db/runpcs.c` and `trcrun.c`; `sys/src/9/port/segment.c`, `devproc.c` and `sysproc.c`, in parts. In 9front only `sys/lib/acid/thread`, compared with Plan 9's: small differences, none that matter here. Nothing was run.

## 1. How Plan 9 does it

**`acid`** is made for several processes with one memory, says its manual.

- It keeps a list of the processes it knows, and one of them is current: registers, memory and stack are of that one. `setproc(pid)` makes another current and adds it to the list. `procs()` prints a line for each: its state, where it is, and a mark at the current one.
- It finds the processes of a threaded program in the program's own data: the thread library keeps a list of them, and `acid`'s library for threads walks it. `threads()` prints where each is, `stacks()` the stack of each, going to each process in turn and back to the first at the end.
- Each process is stopped, started and waited for **by itself**. There is no message for all of them, and none that waits for the first of several. While one is looked at the others run on, unless the user stops each.
- To pass a breakpoint it puts the instruction back, does one step with breakpoints on what can come next, and puts the breakpoint in again. The other processes aren't stopped for that.

**`db`** knows one process. For a program with threads its manual offers a stack from a given pair of stack pointer and program counter.

**The kernel** makes that work: the first write to a text gives the process that is written a text of its own, though it shares all else, and its children start with a clean one. So a breakpoint is of one process, and no other can hit it or run past it. The price: a breakpoint must be set in each process, and one that is started later doesn't have it. A breakpoint that nobody waits for is a note, which ends one process.

## 2. What is different in r9

1. **All have one text.** A breakpoint is there for each member, also for one that starts later. That is what one wants from it. But while the instruction is back in its place for a step, any other that runs goes past it.
2. **A breakpoint that nobody waits for is a fault, and a fault ends all** (T5). In Plan 9 a forgotten process loses itself; here it takes the program with it. So `db` can't watch one member and leave the others alone, not even by looking at each in turn: one that `db` isn't waiting for at that moment would end the program.
3. **Text is written only while no CPU has a member** (T4), so all must be stopped to set a breakpoint at all.

So all members stop together and go on together. A step moves one, and the others stay where they are.

**It can't be done well outside the kernel.** `db` could stop each in turn. But it can only wait for one, and a member may be born between two looks. A helper process for each member could wait, but a new member would still hit a breakpoint before its helper is there, and that ends the program.

## 3. Plan

### In the kernel

Three messages for `ctl`, which mean all that share the memory of the process:

| Message | Does |
|---|---|
| `stopall` | asks each to stop, and waits until all are still |
| `startstopall` | has each that is stopped go on, waits until **one** stops for a reason of its own, asks the others to stop, and returns when all are still |
| `startall` | has each go on, or takes back a stop that is to come |

- **Still** is as today: stopped, or asleep in a call with a stop to come, and on no CPU. Most threads of a program are asleep at any moment, so this must not wait for them.
- **A reason of its own**: a breakpoint, a note, a fault. An `exits` of one isn't, unless it was the last; then the wait fails as it does today.
- **A new member** gets what the others have: the stop that is asked for, and the one who waits. While any member is held by a `stopall`, one that another starts is to stop too, also when only one does a `step`: it starts, and an interrupt stops it at its first instruction or soon after. So none is born running into a program that is stopped, and none hits a breakpoint that nobody waits for.
- **Two at one breakpoint** at the same moment: both stop with that reason, as a stop that is asked for already turns into it today.
- An exec takes a member out, and it goes on without the stop that was to come, as nobody would start it. If it hangs after an exec it stops by itself, which ends no wait of the others. Only a process that is alone keeps its waiter through an exec. A plain fork's child isn't a member.
- The wait is noted in each member's slot, as now, and all of it changes in one hold of `procs`. No new lock.
- **With a process that shares with nobody** each of the three does what `stop`, `startstop` and `start` do.
- **A member that is born, ends or is killed meanwhile** is stopped or gone when the message returns, never running.
- **A sleep that nothing can interrupt** counts as still too. The member may still finish its call in the kernel, but it stops before its next instruction. So `stopall` doesn't wait for a sleep. It waits only for members that a CPU has, and each of those comes to its way to user mode, to a sleep or to its end.
- **Who may write them** must be allowed to control every member, by the check that `ctl` makes for one. If one is refused, nothing is done to any.
- **If the debugger ends or is killed** while all are stopped, they stay so. `echo startall >/proc/<pid>/ctl` has them go on, and `kill` ends them. If it is killed during a `startstopall`, all are asked to stop.
- **If the wait of a `startstopall` is cut short**, by an interrupt or the end of who waits, all are held as by a `stopall`, so one that is born then is to stop too.
- **A trace of a held member** is for that one alone: a note stops it on the way, a fork's child isn't traced, and an exec that leaves others ends it. `ratrace` holds nobody, so for it all stays as it was.
- **A `step` over an exec** that leaves others ends there with `process not stopped`, and the new program runs. The debugger looks at the others from then on, and nobody would start this one.
- **A `start` of one member** ends a wait for all, as it does a wait for one. The others are asked to stop then, as nobody waits for them any more.
- **One that has left** by `exits` or an end, and still closes its files, stands for none of the others: the messages for all give `process does not exist` for it.
- `stop`, `startstop` and `step` stay as they are, for one process. `ratrace` and `stack` use them.
- A file `/proc/<pid>/members`: the pids that share the memory, its own too, in decimal, one in a line, the lowest first, taken in one hold. An open one is of the **memory** that the process had at the open, as an open `mem` is. So a debugger still finds the others when the one it looked at has ended or has execed. That was missing at first: `db program`, `cont`, and a fault in a thread that was started meanwhile left `db` with the number of a process that was gone, and it said "ended". `acid` finds them in the library's data; `db` shouldn't need to know a library.

### In `db`

- `db pid` and `db program` stop and start all from now on. For a program with one process nothing changes, also not in what is printed.
- `threads`: a line for each member: its pid, why it is stopped or `asleep`, and where it is, with `>` at the current one.
- `thread pid`: make that one current. `stack`, `regs`, `mem` and `step` are of the current one. After `cont` the current one stays if it has a reason of its own, else the first in the list that has one is current. Any other with a reason is told of too.
- `stacks`: the stack of each member below its line of `threads`.
- `break` and `delete` hold for all, as there is one text.
- `cont`: each member that stands at a breakpoint is stepped over it first, one after another, with all breakpoints out and all others stopped. Then all are put in, and all go on.
- **At a system call that isn't so**, when there are several: the call may wait for what another member does, and that one is stopped. So `cont` has the member come to the entry of the call by `startsyscall`, and the call is done once all go on. A note that is due stops it before that, and is told. After that a `step` delivers the note, and its handler begins when all go on, with all breakpoints in. A `step` from an entry ends the call and does nothing after it.
- **A member may exec between two looks at it**, and its files are another program's then. So `db` opens or reads them first, and takes that only if the member is still in the open `members`. When a `stopall` went to the other program, `db` starts that again.
- **A change of user** is possible only for a process that has its memory alone: a member that runs, is stopped, is held or is kept after a fault counts, and one that has left doesn't. It takes back what a debugger wanted: a stop to come, a hold and a trace. Who waits gets `permission denied`. Breakpoints stay in the text, as the debugger may not write there any more, so the process dies at the next one. For the host's owner, who may go on, S-127 is to keep the wait.
- **Only a place that was shown is stepped over.** A member may be stopped with the others just as it comes to a breakpoint, or come out of a call right in front of one. It has yet to stop there, and a `cont` that stepped it over that would lose it. So `db` remembers for each member where it was shown to be, and forgets that when it moves. For one process the same holds now: a process that slept in a call right before a breakpoint was stepped over it unseen until now.
- `step` moves the current one only. When its call waits for another member, it would wait for ever: an interrupt ends that, as today, and `cont` has all go on.
- When a member faults the others end, so `db` says so and shows the one that is kept.
- When the current one ends and others are left, another becomes current, and that is said.
- `quit` and the end of the input take the breakpoints out and have all go on.

### Order, each with its tests and one review for both

1. **The kernel's part.** Host tests: a stop with members that run, sleep and are stopped; a start of a member and an end of one at each point of a stop; two breakpoints at once; a kill of the one who waits; a fault during a `startstopall`. A self-test with 4 members on 4 CPUs. Null call, `read` and a byte through a pipe before and after.
2. **`db`.** Host tests of the session with a made-up program of several members. The self-test does what the milestone asks: a breakpoint in a program with two threads stops both, no thread passes it while the other steps over it (each counts how often it gets there, and `db` counts the stops), and the program ends as without `db`.
3. The manual page of `db`.

### Not in it

- Watching one member while the others run. Point 2 of section 2 speaks against it.
- Following a fork's child or another program.
- Names for threads. `lib/thread` could set one later, and `threads` could print it.
- `stack` (1) for all members of a program: easy with `members`, once somebody wants it.

## 4. Open, for whoever reads the plan

- **A member that wakes while `db` writes.** One that sleeps counts as still, but a CPU has it for a moment when its call is done, and a write to the text then fails with `process is running`. `db` sends `stopall` again, which waits for that, and writes once more.
- **A new member during a step over an atomic sequence.** `db` puts breakpoints at the ends of the sequence, and in a handler that runs just then a new member could be started, which nobody waits for. If it came to a breakpoint within that moment, the program would end. Not seen, and not mended.
- **Text of a program that only sleeps.** Today `db` can't write a breakpoint into a process that is asleep in a call; it must be stopped. With several, one that is stopped is enough. If all sleep, it waits as before. The kernel could allow a write to the **text** when all are still, as a call in progress never uses the text. Recommended, but as a change of its own, after these.
- **The names** `stopall`, `startstopall` and `startall` are ours. Plan 9 has none to follow. They are texts for our own device's `ctl`, as `startsyscall` is, and add nothing to 9P. The orchestrator agreed to them on 2026-12-31. The user may still say otherwise, so the kernel's part is in commits of its own.
