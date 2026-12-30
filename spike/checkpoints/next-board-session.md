# The next session at the Pi

For one sitting, from top to bottom: **about 85 minutes**, or 25 for steps 1 to 4 without 1b. One network boot, or two with 1b, then all else from one card. Nothing here was tried on the
board. What says QEMU was seen there. Steps 1 and 2 come first; any other can be skipped, unless it says so.

**Only your card of 31326208 sectors (16039018496 bytes) may ever be written.** Take every other card out of the Pi and of the computer.

Write down for each step: right, wrong or skipped. The console's log has the rest, so keep every log under a name of its own.

## Before: on the build machine (10 minutes, no Pi)

**The kernel** is `r9-spike1` once it has S-69 and this branch. In its worktree this must name two files, or stop and ask:

    ls aarch64/src/ethernet.rs user/archive/rc/bin/sedspeed

**The way back** is 136c723, the last kernel used on the board (29 December, the desktop and acme). It is built already in `/home/dev/code/r9/r9-good`:

    ls -l /home/dev/code/r9/r9-good/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz
    ls -l /home/dev/code/r9/r9-good/target/r9-sd.img

If they are gone, `checkpoints/S-69.md` has how to make them: `cargo xtask image --header-uart` first and `cargo xtask dist --arch aarch64` last, as the image leaves a
kernel in `target` that is no good for `--fallback`.

**The new card image**, with the second `sed` for step 3, and Doom with the game file that lies in the worktree of `r9-spike1`:

    spike/two-seds.sh
    cargo xtask image --header-uart --doom /home/dev/code/r9/r9-spike1/doom1.wad
    spike/two-seds.sh remove

The last line must come before step 1: a kernel that is built with the second `sed` still there has it in `/bin`, and `selftest` fails with `/bin listed what is not bound there`.

**Write it to the card**: `hardware/H5.md`, step 1. Look at the size first: 16039018496, or stop. To keep what is on the card now, copy it before
(`checkpoints/S-69.md`, SD card). **Don't put the card into the Pi yet.**

## 1. Network boot, the slot empty (10 minutes; don't skip)

It comes first since this kernel reads registers of the Ethernet that r9 never read on the board. If that hangs, the board resets itself after 15 seconds and gets the
good kernel. The address is the one that the board asks, which is in its EEPROM: 192.168.1.251 here. The build machine must have it (`hardware/H1.md`, section 5).

    cargo xtask netboot --arch aarch64 --header-uart --no-windows \
        --serve <address>/<prefix> --uart /dev/ttyACM0 \
        --expect spike/board-expect/pi500.txt \
        --fallback ../r9-good/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz

Switch the Pi on. It types by itself.

- **See:** `netboot: ok` after some minutes.
- **Note:** nothing. Keep the log: `cp target/netboot-uart.log ~/board-1.log`
- **If it fails:** the good kernel starts by itself. Keep the log, and stop here: the other steps use the same kernel.

## 1b. What the names in a kernel's panic cost (8 minutes, 2 more before; can be skipped)

It is for your choice in decision 92: the kernel now keeps a record of each call, so that a panic can print its stack with names. In QEMU's count of instructions
a bare call into the kernel takes 5.4 % more by that, and larger work 2 to 3 %. The time on the Pi is not known.

Before, on the build machine, make a second kernel from the same commit without the records. It goes to `target/no-records`, and nothing else changes:

    spike/no-records.sh

Now, with the slot still empty and the cable in, start each of the two kernels in turn, this one first, by the command of step 1 without the lines of `--expect` and
`--fallback`, and with `--console`:

1. in `target/no-records`;
2. in the worktree itself.

Switch the Pi off and on for each. When the shell is there, type this three times, and then Ctrl-] to stop:

    selftest cost

- **See:** three lines that start with `cost:`. The three should be nearly the same.
- **Note:** which three lines are of which kernel. Keep each log under its own name: `cp target/netboot-uart.log ~/board-1b-without.log`, and `-with.log`.
- **What it decides:** if the kernel with records takes much more than 5 % longer for a call, or you don't want to pay this, the records can go, and with them the stacks
  of panics.
- **If the first one doesn't start:** skip this step. That kernel is for nothing else.

## 2. Cold start from the card (5 minutes; don't skip)

Pull the network cable. Take the power away for ten seconds. Put the card in. Log the console, then switch on:

    screen -L /dev/ttyACM0 115200

- **See, on the console,** between `timer: self-test ok` and the first line with `usb:`, one of these:
  - `ethernet: clk_eth ...` and `ethernet: firmware left id 0x...`: all is well, whatever the numbers are;
  - `ethernet: clk_eth ...` and then `... no mac answers, left alone`: well too, and likely here, as nothing used the network.
- **See, on the screen:** a window with a shell. The keyboard works.
- **Bad:** `can't be stopped`, or `a bus error (serror) is pending`: keep the log and go on, if the keyboard works or you can type on the console.
- **Bad:** the first `ethernet:` line and then nothing, again every 15 seconds: switch off, take the card out, and go back (at the end).
- **Note:** a photo of the lines if there is no log.

Then type `cat /dev/sd0/ctl`. The first line must be `geometry 31326208 512`. **If not, switch off and take the card out.**

## 3. Numbers (3 minutes)

In the shell on the console or in a window:

    selftest cost
    sedspeed
    cardspeed

- **See:** a line that starts with `cost:`, ten lines that end with `# done`, and the lines of `hardware/H5.md`, step 4.
- **Note:** nothing with a log. Without one, a photo of each, and of the line `heap: ... free blocks are joined in ... us` from the start (S-35).
- **What they decide:** `heap:` over 1000 us is too long with interrupts off, and wants work. `sedspeed` is for your choice about frame pointers (decision 67): in QEMU's count of
  instructions `sed` was 2.4 % slower than `sednonleaf`. `cost:` is for the times of processes (decision 72).

## 4. Writing to the card, first half (2 minutes)

    cardtest write 31326208

- **See:** `what is past the file system is right` and `the file is right`. `hardware/H5.md`, step 3, has the rest. The second half is in step 7.

## 5. The desktop (15 minutes)

`milestones/M9-desktop.md`, "To try on the Pi", has more. Seen on 29 December already, so not here: typing, ^C, the wheel, the menu with New, Move, Delete and Hide.

| Do | Note |
|---|---|
| Pull an edge and a corner with the left button; Resize in the menu | Is an edge easy to hit? |
| Two clicks on the title, and two more | Full screen and back? Do your clicks count, or come too slowly? |
| Select text with the left button, and by two clicks; middle button: Snarf; Paste in another window; Send | Does it do what you expect? Shift and the right button is the middle one too |
| The scroll bar on the left of a window with much text | Wide enough? |
| `cat /dev/zero` in one window, while you move another; then ^C | Does the mouse hang? |
| Doom in a window: resize it, and make it smaller than 320x200. `cat /dev/audiostat` before and after | Gaps in the sound or the picture? |
| Two Dooms, and delete one | Does the other go on? |

## 6. acme (10 minutes)

`checkpoints/M10-T8.md`, "To try on the Pi", four steps: open `acme` with two or three files.

- **Note:** does anything flicker or stay behind when its window gets another size? Do cut and paste work both ways between acme and a shell? Is it a help or a nuisance that
  the mouse jumps to what button 3 found?

## 7. `halt`, and the card again (5 minutes; needs step 4)

Type `halt` in a window.

- **See:** `init: all memory was given back` on the console.

Take the power away for ten seconds, switch on, and type `cardtest check 31326208`. It must say the same two lines as in step 4.

## 8. Sound after a restart from Raspberry Pi OS (5 minutes)

Switch off, take the card out, and start: without network and card, Raspberry Pi OS comes. Put the card in, and choose Restart there (S-65). If it asks
about the card, cancel, and never let it format anything.

- **See, on the console:** a line that starts with `sound:`, and not `sound: none`. If the clock was off, what the firmware said is there too.
- **Try:** Doom has sound.
- **Note:** is there sound? If not, switch the power off and on: is there then?

## 9. Pulling the plug (15 minutes for five times; last, as it may harm the files on the card)

`hardware/H5.md`, step 5: `powertest write`, pull the plug after ten seconds or so, start, `powertest check`. Five times are enough, twenty are better.

- **See:** four times `is whole`, with the last number that was said, or the one after it.
- **Bad:** `is not whole`, `is not there`, or an older number. Then type nothing more, and leave the card as it is.
- **Note:** how often you pulled it.

Then `hardware/H5.md`, step 6, with the card in the computer. It only reads (5 minutes, can be skipped).

## Going back to the kernel that works now

- **Without the card:** switch off, take it out, put the network cable in. In `/home/dev/code/r9/r9-good`, run the command of step 1 without the lines of `--expect` and
  `--fallback`. Nothing is installed on the Pi, so it gets what that command serves.
- **On the card:** write `/home/dev/code/r9/r9-good/target/r9-sd.img` to it as before, or the copy that you kept. All on the card is lost.

At the end, on the build machine: `spike/no-records.sh remove` if you did step 1b.

## What to send

The logs, or the photos, and your notes. Left out on purpose, as it takes long and nobody has to be there: the 11 boots and `selftest crowd` of `milestones/M9-desktop.md`,
which `netboot --reboot --expect` can do from the build machine.
