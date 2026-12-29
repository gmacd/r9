# Review: T4b joined with T7, on `spike/m13-rp1-usb`

Reviewed twice by the agent that reviewed T4a and T4b: 54a034f, then up to 86a5746. The first time
with one blocker, the second with none. By reading, host tests and QEMU, which has no RP1.

## Is it safe on the board?

- To boot: yes.
- To leave by the reset keys or after a panic: yes, once `usb: rp1 is kept from memory` is there,
  which now comes whether or not the controllers have halted. `rp1 can't be reached` will do too.
  With `rp1 may still use memory`, or without a line, cut the power.
- To leave after `halt`: yes, with both "has halted for the end" lines.
- After a reset by the watchdog: no. Cut the power first.

## What a good boot shows

`port 2: Full speed, 2e8a:0011, a keyboard`. `pi500.txt` also passes with `no keyboard`,
`the keyboard isn't quiet` or `configuration is odd`, so look for those by eye: the keyboard wasn't
tested in full then.

## Findings

1. Fixed, blocker: the self-test hung if a keyboard's endpoint failed or a report came at the wrong
   moment. 13 faults were tried on `virt`, and it ended with each.
2. Fixed: leaving r9 rested on what "halted" means with transfers queued. RP1's bus mastering is
   always cleared at a reset and after a panic.
3. Fixed: `deconfigure` gave the controller address 0, which it ignores.
4. Git merged two files wrongly without a conflict; `#u` would have been missing on RP1.

## Not caught by a test

`stop` that treats a reset like a halt: the board shows it, as the line above would be missing.
`release` that disables a slot without the turn: a test with a second process is worth having.

## Gate, Miri and stress

On 86a5746: the gate passed; 113 tests of the USB code and `dma` pass under Miri, with no undefined
behaviour; 120 of 120 boots of `virt` and 40 of 40 of `raspi4b`.
