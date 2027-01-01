# S-129: Hot-plug for the SD card

Status: open, design only — no code yet
Found: 2027-01-01, by reading the SD driver, `#S`, `init`, `diskfs`, and Plan 9's and 9front's disk code

## The problem

The SD slot of the Pi 4 and the Pi 500+ takes a card that can be put in and taken out, but r9
treats the slot as a thing of boot time. The driver probes once, at `emmc::init`
(`aarch64/src/emmc.rs:47`, called from `aarch64/src/main.rs:216`), and serves the one controller
that has a card then. A card put in later is never seen: `#S` stays empty, `init` has no disk, and
the home stays in memory (decision 27). A card taken out is worse: `#S` goes on serving it as a
disk, every read and write fails, and `diskfs` keeps the mount up until someone notices and
unmounts.

What is wanted is the thing USB already has in r9: a card that comes in becomes a disk that
programs can use, and a card that goes out stops doing harm. This issue is the design for that.
It is design only; there is no code here, and the decisions below are marked for Graham.

## The state of things now

- **One probe, at boot, once.** `emmc::init` walks the controllers of `CONTROLLERS`
  (`aarch64/src/emmc.rs:25`), silences each, and serves the first that has a card
  (`serve`, `aarch64/src/emmc.rs:93-105`). The radio controller is left alone as `non-removable`
  (`aarch64/src/emmc.rs:67`). With no card at boot, nothing is served and nothing is ever tried
  again.
- **A slot is set once and never cleared.** `#S` is `port/src/devsd.rs`: four slots (`NDISKS`,
  `port/src/devsd.rs:59`); `register` takes the first slot whose cell is empty
  (`port/src/devsd.rs:459-464`). Each slot's disk is an `Once<&'static dyn Disk>`
  (`port/src/devsd.rs:220-224`) — set by the first caller and readable after, with no way to take
  it back (`port/src/once.rs`). There is no unregister or remove path in `devsd.rs`, and the
  `Dev` trait (`port/src/dev.rs:286`) has no hook for one either.
- **The driver already expects to be pulled from.** Every wait for the controller has a limit,
  "as a card can be pulled out" (`port/src/sd/mod.rs:10`); a card that does not answer gives
  `ERR_SILENT` (`port/src/sd/host.rs:79`, `port/src/sd/host.rs:283`); `Card::start` returns
  `None` for an empty slot (`port/src/sd/mod.rs:94-113`); and `recover`
  (`port/src/sd/mod.rs:191-203`) is the spec's stop-and-wait after an error
  (`port/src/sd/mod.rs:179-183` fails a transfer with `ERR_IO` after it).
- **Card detect is never looked at.** The events the driver enables are command complete, transfer
  complete, the two readys and errors only (`port/src/sd/host.rs:66`). The controller's
  present-state "card inserted" bit (bit 16, H 2.2.12; `spike/reference/sd.md:39-40`) and the
  normal status's inserted (6) and removed (7) bits (`spike/reference/sd.md:45-46`) are neither
  enabled nor read.
- **`init` mounts at boot, once.** The first disk with a file system goes to `/n/disk`
  (`user/init/src/main.rs:285-307`, decision 27); partitions are told to `#S/sdN/ctl` with `prep`
  (`user/init/src/main.rs:331-350`, decision 28); `usbd` is started once
  (`user/init/src/main.rs:233`). Nothing runs again when a disk appears.
- **`diskfs` copes with a failing disk but not with a gone one.** After a write fails it stops and
  refuses every further change (`lib/diskfs/src/fs.rs:242-248`, `ERR_STOPPED` at
  `lib/diskfs/src/lib.rs:205`); reads fail with "cannot read disk"
  (`user/diskfs/src/main.rs:335-343`). The mount stays until someone unmounts it.
- **There is no card-detect r9 can read yet.** The Pi 4's slot is `broken-cd`: "the card detect
  can't be used" (`spike/reference/sd.md:100`). The Pi 500+'s card detect is AON GPIO 5
  (`spike/hardware/pi500plus-bringup.md:142`); its device tree says `cd-gpios = <&gpio 5 1>` —
  phandle 13, the `brcm,bcmstb-gpio` block at `0x7d517c00`, with a pull-up in the
  `emmc_aon_cd_pins` pinctrl group — and r9 has no driver for that block (`aarch64/src/registers.rs`
  covers only the mini UART's pins; the bring-up doc notes the on-board signals live on
  `brcm,bcmstb-gpio`).
- **The BCM2712's own card detect may not be trustworthy.** The cfg register's `0x44` bits 1:0
  decide whether it works, and "card inserted" is not to be trusted after a write
  (`spike/reference/sd-high-speed.md:82`).
- **The other architectures have no disk at all.** There are no `devsd` or virtio references in
  `x86_64/src` or `riscv64/src`; `port/src/virtio/blk.rs` is used only from
  `aarch64/src/virtio.rs:90`. Hot-plug here is an aarch64 and Pi matter; x86-64 and riscv64 are
  out of scope and need nothing.

## What Plan 9 and 9front do, and why they don't solve it

- **Plan 9 assumes one card.** "Assumes only one card on the bus"
  (`plan9/sys/src/9/port/sdmmc.c:6`). `mmcpnp` (`plan9/sys/src/9/port/sdmmc.c:120`) is registered
  as `.pnp` (`:307`) and probes at boot. No detect, no poll, no hot-plug.
- **9front's `#S` has a config path, and it is a dead end.** Devices are probed at boot (`sdreset`,
  `9front/sys/src/9/port/devsd.c:374`) and named (`sdadddevs`, `:389`). There is
  `configure`/`unconfigure` (`sdconfig`, `9front/sys/src/9/port/devsd.c:1674`; `configure`, `:1609`;
  `unconfigure`, `:1640`) for "PCMCIA-like" devices, reached through a legacy ctl wormhole
  (`:1381-1387`) that 9front's own comment calls "wrong for so many reasons. This code must go."
  (`:1791-1793`). `unconfigure` refuses while anything holds the device open — `Einuse` if
  `sdev->r.ref` (`:1653`) — so it is a planned attach and detach, not a surprise pull. The generic
  `devremove` is `error(Eperm)` (`9front/sys/src/9/port/dev.c:422`). Genuine surprise removal of a
  `#S` disk is not solved in Plan 9 either: the kernel's answer is "don't, or go through config
  while nothing is open."
- **Where 9front does embrace hot-plug, it is in user space.** The kernel's `devusb` says the root
  hubs "can never be removed" (`9front/sys/src/9/port/devusb.c:20-21`); `usbd`
  (`9front/sys/src/cmd/nusb/usbd/`) watches hub ports and posts attach and detach events; and a USB
  disk is served by `nusb/disk` (`9front/sys/src/cmd/nusb/disk/disk.c`), a user-space 9P file
  server that posts its own srv name (`:1135`) — not a `#S` device at all. Mounting is a user or
  script action.
- **Why they don't solve it.** In Plan 9's design a `#S` device is a boot-time thing. The config
  path exists for cards that announce themselves through a socket (PCMCIA, CompactFlash), refuses
  removal while the disk is in use, and is vestigial even in 9front. The one place 9front accepts
  hot-plug, USB, it moved the whole device out of the kernel.

## The design

The shape follows decision 25, which Graham chose for USB: the controller in the kernel, the
policy in user space (`spike/decisions.md`, decision 25). The kernel notices cards coming and
going and keeps `#S` honest; a small daemon does for a card that arrives later what `init` does
for the one that was there at boot. This is r9's own model — `usbd` — applied to SD, and it is the
same split 9front's USB uses. It is not Plan 9 `#S` parity, because Plan 9 `#S` has no hot-plug;
the parity points are marked below.

### Detecting the card

**Polling, not interrupts, for now.**

- **Insertion.** The watcher tries `Card::start` on every controller that has no live disk. That
  function already returns `None` for an empty slot (`port/src/sd/mod.rs:94-113`), so detection is
  the probe that exists, run again. The interval is about a second; the watchdog kproc
  (`aarch64/src/watchdog.rs:178`, sleeping at `:185`) is the precedent for a kernel thread that
  polls forever.
- **Removal.** For each live card, one cheap check per poll: the present-state "card inserted"
  bit (bit 16) if measurement shows the board sets it, and otherwise a CMD13 (`SEND_STATUS`, one
  command, no data). When the check fails, the unit is marked gone (below). A card pulled between
  polls is caught all the same by the next I/O, which already fails on a pulled card
  (`port/src/sd/host.rs:283`, `port/src/sd/mod.rs:179-183`).
- **Why not interrupts.** An interrupt scheme needs card detect that is wired and enabled and that
  the boards agree on. The Pi 4's slot is `broken-cd` (`spike/reference/sd.md:100`); the Pi 500+'s
  detect is an AON GPIO r9 cannot read yet, and the controller's own detect may be untrustworthy
  (`spike/reference/sd-high-speed.md:82`). The SDHCI insert and remove status bits exist
  (`spike/reference/sd.md:45-46`) but the driver never enables them (`port/src/sd/host.rs:66`),
  and the Pi 4's two controllers share one interrupt (`aarch64/src/emmc.rs:45-46`; a GIC handler is
  set once per id, `aarch64/src/gic.rs:114`, `aarch64/src/gic.rs:119`), so a second controller
  going live on the same line would need one handler that reads both. Polling costs at most a
  second's latency on a human-scale event and avoids all of it.
- **A later refinement, after measurement.** On the Pi 500+, either read AON GPIO 5 (a small
  read-only probe of the `brcm,bcmstb-gpio` block at `0x7d517c00`, from the `cd-gpios` property in
  the device tree), or use the controller's own insert/remove interrupts if the board measurement
  shows its card detect works. Per `spike/PROCESS.md`, measure on the board and write the result
  into `spike/reference/` before any of this is coded.

### Registering a card: the way in

- The kernel keeps every candidate controller alive from boot — mapped and silenced, with or
  without a card. Today `emmc::init` serves only a controller that has a card at boot
  (`aarch64/src/emmc.rs:47-61`); the radio is still skipped (`aarch64/src/emmc.rs:67`).
- The watcher probes the controllers with no live disk. On a card it does what `serve` does today:
  take the interrupt (`aarch64/src/emmc.rs:97-101`), `go_live` (`:102`), and register in a free
  `#S` slot (`:103`).
- The card object must live as long as the slot uses it. Today it sits in a static `Once`
  (`aarch64/src/emmc.rs:43`); with hot-plug it needs a per-controller home that can be replaced —
  a leaked box, or a fixed slot with a state machine. This is delicate lifetime work, and per
  `spike/PROCESS.md` it should go to Opus, or be reviewed hard whoever writes it.
- The Pi 4's shared interrupt keeps its current rule: one live card per interrupt line. The
  watcher does not bring a second controller on a shared line live while the first is live. No
  board has two slots — the Pi 4's second controller is the radio, and QEMU's `raspi4b` has its
  card on one controller (`spike/reference/sd.md:104-108`).

### Removing a card: the way out, and safety on removal

- `devsd` gains a removal path. A unit goes live, then gone, then absent. A gone unit fails every
  operation on its Chan with `ERR_IO` — the honest "the disk is not answering" — and its name
  leaves the `#S` listing, so a walk or a new open of `sdN` gets `ERR_NOENT`.
- **The slot is not reused at once.** The qid encodes the slot number
  (`port/src/devsd.rs:406-407`, decoded at `:416-417`), so an old Chan left open on `sdN` would
  silently become the new card registered in `sdN` — partition ids start again from the same
  numbers, and the old Chan's `data` would read the new card's. Plan 9's answer is to refuse
  removal while anything is open (`Einuse`, `9front/sys/src/9/port/devsd.c:1653`). r9 does the
  same for a planned removal, and for a surprise pull keeps the slot reserved until every Chan of
  the old card has closed. The per-partition opens counters already exist
  (`port/src/devsd.rs:124`, `:204`, `:212`); opens of `ctl` would need counting too. The
  alternative — a generation number in the qid — changes the qid encoding and is more work for no
  gain while the reserve rule stands.
- **What a pull loses.** The card's cache is off (`spike/reference/sd.md:94-95`), so a write the
  card acknowledged is on the card before the acknowledgment; a pull afterwards loses nothing that
  was said to succeed. A pull in the middle of a write fails that write; `diskfs` then stops and
  refuses every further change (`lib/diskfs/src/fs.rs:242-248`), reads fail until the card is
  back, and the journal and `diskfs -r` repair the card at the next mount. The mount is broken but
  honest; nothing in the kernel corrupts anything by pulling the plug.
- **The kernel does not unmount, and does not kill `diskfs`.** Plan 9's `devremove` is `Eperm`
  (`9front/sys/src/9/port/dev.c:422`), and r9's `usbd` treats a detached device as no fault and
  reports it, tearing down nothing else (`user/usbd/src/main.rs:44`, `DETACHED`). Policy stays in
  user space.
- **A related open issue.** S-73: a program that runs keeps the disk in use after `unmount`. With
  a pulled card, `unmount` may be refused, or the mount may stay broken until the program ends.
  This design does not change S-73, but the daemon's report should name who keeps the disk, as
  S-73 itself suggests.

### `init`, `diskfs`, and the daemon

- `init` runs once and has chosen its home (decision 27); a card that arrives later must not move
  the home. What a hot card needs is what `init` does at boot: `prep` the table to `#S/sdN/ctl`
  (decision 28; `user/init/src/main.rs:331-350`), run `diskfs`, mount.
- A small daemon, started by `init` beside `usbd` (`user/init/src/main.rs:233`), does this for
  cards that come later. It lists `#S` about once a second — the same `Dir::open("#S")` `init`
  uses (`user/init/src/main.rs:319`). A disk new to it gets `prep`, `diskfs` with the same
  arguments `init` uses (`user/init/src/main.rs:293`), and a mount; a disk that has gone gets its
  mount unmounted, or reported with who keeps it if `unmount` refuses.
- Where to mount is a decision for Graham, below. The recommendation: `/n/disk` if nothing is
  mounted there, else the next free `/n/diskN`; never move the home; print where it went.
- `diskfs` itself needs no change for the basic design — its stop-on-write-failure is the safety
  net. A later refinement: `diskfs` could notice its own files are gone and end itself, as 9front's
  `nusb/disk` ends on detach (`9front/sys/src/cmd/nusb/disk/disk.c:249` posts a shutdown note);
  that would free the slot sooner. It is left out of the first design.
- **Relation to M24.** M24 (`spike/milestones/M24.md`) would make the SD driver a user program,
  `sdd`, and says "`diskfs` must bear a disk that goes away and comes back". This design is the
  first half of that requirement. If M24 lands, the watcher and the daemon merge into `sdd`, and
  the `#S` register and remove path stays as it is. The design keeps the policy in one place — the
  daemon — so that it can move as one piece.

### What is r9-specific, and what is Plan 9 parity

- **Parity with Plan 9:** the `#S` file layout (`sdN` with `data`, `part`, `ctl`); partitions told
  through `ctl` (decision 28); one writer per disk (decision 26); and a planned removal refused
  while the disk is in use, as Plan 9's `Einuse` does (`9front/sys/src/9/port/devsd.c:1653`), which
  is the model for the reserve rule.
- **r9-specific:** the watcher kproc and the register and remove path in `devsd` — Plan 9 has no
  surprise-removal path in `#S` at all; the daemon and its mount policy — Plan 9 mounts through
  config or by hand, and 9front's USB does it in user space, which is the closer relative; and
  polling for detect, because the Pi boards' card detect is awkward where Plan 9's PCMCIA and CF
  announced themselves.
- **A deliberate departure:** Plan 9's config wormhole is not copied — 9front itself calls it wrong
  (`9front/sys/src/9/port/devsd.c:1791-1793`). r9's daemon takes its place.

## Open questions for Graham

1. **Mount policy** for a card that arrives after boot: mount it — where, `/n/disk` if free and
   else `/n/diskN`? — or only expose it in `#S` and let the user mount? The recommendation above
   is auto-mount at the first free place, never touching the home (decision 27).
2. **A card pulled while mounted:** should the daemon unmount automatically, or leave the broken
   mount for the user? `usbd` leaves USB disks alone; Plan 9 refuses removal while in use.
3. **Detection source on the Pi 500+:** poll the controller's present-state bit (it may work, but
   `spike/reference/sd-high-speed.md:82` says it is not to be trusted after a write to `0x44`), or
   read AON GPIO 5 from `cd-gpios` (needs a small read-only probe of the `brcm,bcmstb-gpio`
   block)? The board measurement decides; the design polls either way for now.
4. **Polling interval** — a second is proposed — and whether a live card gets a CMD13 every poll
   or only when its I/O fails.
5. **Slot reuse:** the reserve rule above (reuse only when no Chan of the old card is open), or a
   generation number in the qid? The reserve rule is recommended; both are delicate lifetime work
   and should go to Opus.
6. **Timing:** land this now with the kernel driver, or wait for M24's `sdd`? M24 is low priority
   and after M20 (`spike/STATUS.md`); the design works with the kernel driver now and migrates
   cleanly.
7. **The daemon's name and place:** a new small program started by `init` beside `usbd`, as
   proposed — or a thread in `init`? `init` is one-shot by design, so a separate program is
   recommended.
8. **Testing:** can QEMU's `raspi4b` model insertion and removal (the monitor's `card_insert` and
   `card_eject`), or must the hot-plug check be a board procedure? If a QEMU check is wanted, note
   that it must not change the gate's QEMU flags or boot timeouts.

## The shape of the implementation (no code)

1. **Measure first** (`spike/PROCESS.md`'s clean-room rule). On the Pi 500+: read the present-state
   "card inserted" bit with and without a card, and check whether the controller's own card detect
   works (`0x44`); read AON GPIO 5 through the `brcm,bcmstb-gpio` block at `0x7d517c00` with a
   small read-only probe. On the Pi 4: confirm `broken-cd` means the bit never sets, and see what
   QEMU's `raspi4b` does. Write the results into `spike/reference/sd.md` or a new hardware note.
2. **`devsd`: the slot lifecycle** — live, gone, absent; a gone unit fails its operations and
   leaves the listing; a slot is reusable only when nothing of the old card is open; `ctl` opens
   counted. This replaces the `Once` per unit with a settable cell under the right lock, and is the
   delicate part: Opus, or a hard review. Tests in `port/src/devsd/tests.rs` with the in-memory
   `Memory` disk: register, remove, operations fail, re-register, and no aliasing of an old Chan
   onto a new card.
3. **`aarch64/src/emmc.rs`: the watcher.** Keep every candidate controller mapped and silenced at
   boot, with or without a card; a kproc (the watchdog pattern, `aarch64/src/watchdog.rs:178`)
   probes empty controllers about once a second and checks live ones; on a card, do what `serve`
   does today; on a gone card, mark the unit gone and silence the controller (`aarch64/src/gic.rs`
   has `mask`, `:338`). Keep the one-live-card-per-shared-interrupt rule. Tests follow the existing
   device-tree test pattern in `aarch64/src/emmc.rs` (the two DTBs are already included there).
4. **The daemon.** A small user program, started by `init` beside `usbd`
   (`user/init/src/main.rs:233`), that lists `#S`, runs `prep` and `diskfs` and mounts for a new
   disk as `init` does (`user/init/src/main.rs:285-350`, shared or repeated — a decision), and
   unmounts or reports for a gone one. It follows `usbd`'s shape: a process per board, a note group
   of its own, and errors reported, not fatal (`user/usbd/src/main.rs`).
5. **A check.** A QEMU check if `card_insert`/`card_eject` work on `raspi4b` (question 8), and a
   board procedure for the Pi 500+ either way, in the shape of the existing `spike/card-check.sh`
   and `spike/disk-check.sh raspi4b fs`. Whatever is chosen, it must not change the gate's QEMU
   flags or boot timeouts.
6. **Records.** A decision in `spike/decisions.md` once Graham answers the questions above; this
   issue updated with what was built and measured.

## Testing notes

- The unit tests of step 2 run in `cargo xtask test` on every architecture; `devsd` is in `port`
  and is arch-free.
- The watcher's device-tree tests run on every architecture (they only parse the DTBs).
- The end-to-end check needs a card that comes and goes: QEMU's `raspi4b` if the monitor supports
  it, else the Pi 500+ board by hand, with the build hash recorded as every gate run does.
- Nothing here changes the gate's QEMU flags (`-icount`) or `BOOT_TIMEOUT`; that is Graham's call.