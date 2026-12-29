# Review: M8 merged with USB and Doom

Reviewed: merge fe25651 (`spike/m8-smp` into `spike/m14-play`) at 36852a7, by an agent that didn't write it. The later merges of `spike/m8-smp` (its crowd check and the console's backspace) aren't covered.

**Verdict: merge, and it may run on the Pi.** The hand resolutions are right, and nothing of either side was found lost.

| # | Severity | Finding | Shown by | Now |
|---|---|---|---|---|
| 1 | should fix | A device that is let go gives the command turn back before the driver has forgotten its slot. Another process that attaches a device just then is given the same slot and fails with "the usb controller contradicts itself"; the device is dead until it is plugged in again. Memory is safe. | experiment | fixed, with a test that fails without it |
| 2 | minor | A paragraph at the top of `port/src/devcons.rs` describes one source of input and is false for two | reading | deleted |
| 3 | minor | The reset keys don't silence HDMI sound, which goes on if the reset fails | reading | fixed |

## What was run

At 36852a7, in QEMU:

- `cargo test -p port`, `spike/boot-check.sh virt` and `raspi4b`: ok.
- On `virt` with six processes keeping the CPUs busy:
  - 149 and 184 rounds of plugging and unplugging at random: no panic.
  - Both keyboards typing into one line, 28 lines: every character arrived, and echo and input agreed.
  - The reset keys from the UART and the USB keyboard, 18 times: all booted again.
  - A panic put into the UART's handler and the USB keyboard's process, 18 times: the message came out each time.

## Not checked

- Anything on the Pi: RP1's controller, HDMI sound, the display, and real memory ordering. QEMU doesn't show a missing barrier.
- Doom itself, a panic while another CPU holds the command turn, and Miri.
- `xtask/src/frames.rs`, `port/lib/test/fdt/test7.*` and `port/src/syscall/tests/notes.rs`, which both sides changed.
