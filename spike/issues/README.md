# Spike issues

The `R9O-<n>.md` files were imported from Linear team R9O on 2026-12-25. The spike doesn't update Linear; these files are the record for spike work. New spike issues are named `S-<n>.md`.

| ID | Title | Priority | Project | Milestone |
| --- | --- | --- | --- | --- |
| [R9O-5](R9O-5.md) | MCS unlock can hang forever | High | Port core | M1 |
| [R9O-6](R9O-6.md) | Make Lock sound: unique lock nodes, no &mut to the shared MCSLock | High | Port core | M1 |
| [R9O-7](R9O-7.md) | Global allocator: unsafe handoff between CPUs, and one copy in port | No priority | Port core | unassigned |
| [R9O-8](R9O-8.md) | BumpAlloc::try_alloc panics on overflow instead of failing | No priority | Port core | unassigned |
| [R9O-9](R9O-9.md) | Console: setup deadlocks on error, and set_uart forces unsafe statics | No priority | Port core | M1 |
| [R9O-10](R9O-10.md) | Page allocator: RAM above 4 GiB, usage reporting, alignment contract | Low | Port core | unassigned |
| [R9O-11](R9O-11.md) | Delete unused port code: dat.rs types, maths helpers, bitflags | No priority | Port core | M1 |
| [R9O-12](R9O-12.md) | FDT: malformed input panics, and parent lookup rescans the tree | Low | Port core | unassigned |
| [R9O-16](R9O-16.md) | Page tables are aliased &'static mut, and map operations are unlocked | Low | aarch64 | unassigned |
| [R9O-18](R9O-18.md) | VM tests: simulate real recursive addressing, cover error paths and asm layouts | Medium | aarch64 | unassigned |
| [R9O-19](R9O-19.md) | Exception entry clobbers x0, shares one stack, and unmasks IRQ too early | No priority | aarch64 | M1 (done) |
| [R9O-21](R9O-21.md) | Boot: put CPU state in known values, and report pre-MMU failures | No priority | aarch64 | M1 (done) |
| [R9O-22](R9O-22.md) | Device mappings overlap, and device helpers panic | Medium | aarch64 | M1 |
| [R9O-23](R9O-23.md) | Mini UART uses BCM2835 pull registers that BCM2711 doesn't have | No priority | aarch64 | M1 (done) |
| [R9O-24](R9O-24.md) | Mailbox messages are malformed and read unsoundly | No priority | aarch64 | H4 (done) |
| [R9O-25](R9O-25.md) | MMIO helpers are safe functions that can write anywhere | No priority | aarch64 | M1 (done) |
| [R9O-26](R9O-26.md) | Delete aarch64 dead and debug code | No priority | aarch64 | M1 (done) |
| [R9O-40](R9O-40.md) | check and clippy analyse a different target from build | No priority | Build and CI | unassigned |
| [R9O-43](R9O-43.md) | Editing a kernel.ld template doesn't trigger a relink | No priority | Build and CI | unassigned |
| [R9O-46](R9O-46.md) | QEMU invocation quirks in xtask | No priority | Build and CI | unassigned |
| [R9O-49](R9O-49.md) | Code that a future Rust will reject | No priority | x86-64 | not planned (decision 16) |
| [R9O-52](R9O-52.md) | Boot identity map is a 1 GiB writable block that stays live until the first user process | Medium | aarch64 | unassigned |
| [R9O-53](R9O-53.md) | map_phys_range leaves earlier pages mapped when it fails partway | No priority | aarch64 | unassigned |
| [R9O-54](R9O-54.md) | Boot writes data with the MMU off but doesn't invalidate the caches before reading it cacheable | No priority | aarch64 | H1 (done) |
| [R9O-55](R9O-55.md) | Kernel stack has no guard page, and a fault in the fatal path recurses silently | No priority | aarch64 | unassigned |
| [R9O-57](R9O-57.md) | GICv2 driver and IRQ dispatch | No priority | aarch64 | M1 (done) |
| [R9O-58](R9O-58.md) | Generic timer tick | No priority | aarch64 | M1 (done) |

## Raised by the spike

| | Title | Milestone |
|---|---|---|
| S-1 | Messages printed before the console is set up are lost | M3 |
| S-2 | The page allocator uses memory nodes marked disabled | M3 |
| S-3 | One raspi4b boot check in forty failed after preemption went in | M4 |
| S-4 | User programs cannot use FP or SIMD | done |
| S-5 | exec reads the whole program into one static buffer | done |
| S-6 | A killed process that is asleep stays asleep | done (M6-T1) |
| S-7 | rfork copies the address space with interrupts masked | done (M8-T1) |
| S-9 | Timing windows in self-tests can fail on a stalled host | done |
| S-10 | The flat kernel image seems to carry .bss as file bytes | unassigned |
| S-14 | QLock releases its lock before sched: unsafe on several CPUs | done (M8-T3) |
| S-15 | A removed mount point strands its mount | unassigned |
| S-16 | The srv table is global with no owners | unassigned |
| S-17 | proc and srv files have no owner or mode | unassigned |
| S-18 | rfork and the boot name space use most of a kernel stack | done |
| S-19 | What the mount device does not do | M6 |
| S-20 | Large address spaces mask interrupts, and cannot fork | unassigned |
| S-21 | Program text is not shared | done (M8-T2) |
| S-22 | No exclusive create | unassigned |
| S-23 | A kernel device's stat has no device letter and no permissions | done |
| S-24 | A write tried again after a handled note: shared offsets, and a server saying `interrupted` | unassigned |
| S-25 | A seek cannot be from the end of a file | done |
| S-26 | Console echo can show the wrong thing (dropped echo and ^U, split characters, polling) | unassigned |
| S-27 | What an interactive session lacks: history, a profile, users, a key to stop a program that ignores interrupts | unassigned |
| S-28 | Left in rc and init: a note just before a read is seen a line late; two ^C within 10 ms count as one; init's failed fork and wait paths are untested | unassigned |
| S-29 | diskfs at size: mkfs, mount, check and create cost at hundreds of GB; stack figures unguarded; one flush an operation | open |
| S-30 | Left in the virtio disk driver: a broken device holds its callers; a late failure keeps a disk place | open |
| S-31 | Left in the disk's file server: a file that is no disk can be served twice | open |
| S-32 | A failed write to diskfs can change a file and not its version, which shared text relies on | done (M7-T7) |
| S-34 | A raspi4b boot stops at a typed key, once in 40 boots | done: the keys were read by a grep |
| S-35 | Freed heap memory keeps its size for good: a heap once filled with one size has none for others | done |
| S-36 | The preempt self-test timed out on a loaded host | done (M8-T7) |
| S-37 | Each interrupt from user mode takes the lock of the process table | open |
| S-60 | Stop the shell on the serial console, once the desktop can do without | after M9 |
| S-61 | Keep the text of a program for a while after its last process | measure at M9-T15b, T16 |
| S-62 | The boot self-tests leave ended processes in the process table | done (M9) |
| S-63 | Unit and boot checks depend on a quiet machine | one of five open |
| S-64 | Left in disks that can only be read: images on them, harmless leftovers, a card taken out | open |
| S-65 | No sound when the Pi 500+ is restarted from Raspberry Pi OS: HDMI's clock is off | done |
| S-66 | Under QEMU on a busy host, four CPUs stand still for seconds, waiting for the process table | done with S-93, as far as can be told |
| S-67 | A window stays when its program has ended and one with `&` goes on | decided (151); written on `spike/s67`, and one reading to be confirmed by Graham |
| S-68 | `halt` ends programs without a word, so unsaved text is lost | done |
| S-69 | RP1's Ethernet may still receive into memory after a network boot | done; on the board the firmware stops it itself |
| S-73 | A program that runs keeps its disk in use, and its file after a removal | open |
| S-80 | `kill name \| rc` stops at the first process that has already ended | done |
| S-81 | A program with many small allocations gets slow with their square | done |
| S-82 | On a slow or busy machine `halt` cuts a shell off in its `sigexit` | done |
| S-83 | A second interrupt gives a prompt while the program still runs | closed: meant so, and on the page of `rc` |
| S-84 | A server's owner names and errors reach the terminal unchecked | done |
| S-85 | Four bytes from any program end a file server | done |
| S-86 | A `mount` that is killed at the wrong moment ends the server | open |
| S-90 | What a cut replacement of a file leaves beside it | closed |
| S-91 | Saving over a file takes three times as long as a new one | a cache is made, the board's figures are to come |
| S-92 | While a file is replaced, there is a moment without it | left as it is (decision 150) |
| S-93 | On a busy host a script of a few commands takes half a minute, or r9 stands still | done, but for the board |
| S-94 | Near the end of its stack, a panic can't print the stack | open |
| S-95 | A read or write of 8 KiB spends most of its time zeroing a buffer | done, but for the time on the board |
| S-96 | `stop-check` failed once with "not all stopped", and nobody knows why | open |
| S-97 | `brk`, an attach and the start of a member wait while a neighbour copies a large program | open, rare |
| S-98 | A large program to which notes come often can't fork | open |
| S-100 | A panic inside a note handler can hang, or end without a record | done |
| S-101 | A command can have only 64 arguments | done |
| S-102 | A window shows the last program's picture before the next one draws | done |
| S-103 | `shutdown` and `reboot` | done |
| S-104 | A test can take all of the machine's memory | done |
| S-105 | A disk that fails to read can leave a wstat half done | open |
| S-106 | An open `/proc/n/mem` doesn't keep the memory of its moment | done |
| S-107 | A `mount` of a server that doesn't answer needs two `^C`, and stays asleep | open |
| S-108 | A file that is replaced loses its group | done |
| S-109 | Another user who makes names in a loop still keeps windows away | done, but for two small points |
| S-120 | A write to the SD controller's clock register could be lost while the card's clock is slow | open, never seen |
| S-121 | A program can't ask how much memory is free | open |
| S-122 | `acme` said nothing of a save whose name may not be on the disk | closed |
| S-123 | A test of the TFTP server failed when its thread was late | closed |
| S-124 | The virt selftest outgrew its 90 s boot budget | done, by the selftest split |
| S-125 | One user can take all open files of `diskfs`, and nobody else gets to the disk | done |
| S-126 | A kill could leave half a message in a pipe | closed |
| S-127 | A process that changes its user while it is debugged | open, before M20-T9 is merged |
| S-128 | One user can fill the kernel's memory, and the owner can then neither start nor end a program | open, before T10 |
| S-129 | Hot-plug for the SD card: detecting, registering and removing cards | open, design only |
