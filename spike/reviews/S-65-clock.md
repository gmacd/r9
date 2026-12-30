# Review of a rate for HDMI's clock (S-65)

**Verdict: no blocker, good to merge.** It is already in `spike/integrate8` as 15ff499. Findings 1 and 2 are small and should be mended soon. The rest are notes.

"Read" means read in r9's files. "Looked up" means the firmware wiki's "Mailbox property interface" page, seen through a fetch tool that summarised it.

**Disclosure:** I opened no Linux source. But one web search returned, unasked, a summary with two quoted comments from Linux's `clk-raspberrypi` driver: on turbo, and on HDMI's clock left at 0 Hz. No finding rests on them. You decide whether that matters under the project's rule.

## Findings, worst first

1. **The comment on the turbo word is wrong.** `mailbox.rs:292-293` says that 0 "leaves the firmware's other settings as they are".
   - The wiki says the reverse: by default, raising the ARM clock above its default also changes voltage, SDRAM and GPU rates. A 1 skips that. (Looked up.)
   - As the wiki has it, this concerns only the ARM clock, so 0 does no harm for clock 13. But `set_clock_rate` is public and takes any id, so the comment would mislead its next user.
   - Mend: correct the comment, or send 1 if "leave the rest alone" is what is meant. A changed word needs a new try on the board.

2. **The reference sheet was not updated.** `spike/hardware/bcm2712-hdmi-audio.md:209` still says that setting clock 13 "should not be needed with a picture on the screen". The board has shown otherwise. The sheet also lacks the layout of tag 0x0003_8002 and its turbo word. PROCESS.md says the document is completed before the code. (Read.)

3. **A clamped rate is accepted.** The firmware may clamp the rate, and it answers with the rate it took. (Looked up.)
   - `set_clock_rate` (`mailbox.rs:300-311`) drops that answer. It also doesn't check the answer's length, as `response_value` does.
   - `start_clock` (`hdmi.rs:244`) then accepts any rate above 0. The sheet (line 205) gives 120 MHz or more, and 1% above the TMDS rate.
   - A rate that is too low would be printed, not refused. The board gave 648,006,592 Hz, so this is not seen in practice.

4. **The two paths ask for different proof.** The comment at `hdmi.rs:228-230` says a set rate isn't enough and a measured one is needed. That holds only after a mend.
   - If the firmware says "on" with a rate at first, line 235 returns without measuring. That is as before, so no regression.
   - The clock is also not measured before the mend. So the log can't tell whether it really stood still or was only reported as 0 Hz. A measurement in the "before" line would settle that.

5. **One case is stricter than before.** A clock that is off but has a rate was only turned on. Now it is also set to 648 MHz, and must be measured. If the firmware doesn't answer the measuring tag, there is no sound where there was some. This is the safe side. (Read.)

6. **Small things.** (Read.)
   - `mailbox.rs:295`: 36 and 12 are bare numbers. `request_message` and `framebuffer_request` use `size_of` for the whole size. The test does pin both.
   - `mailbox.rs:123-125`: "It fits the longest value we ask for" now has an exception.
   - `mailbox.rs:304-309`: the check of the response is now written a third time.
   - `hdmi.rs:247`: "HDMI's clock stays off" is also said when it is on without a rate.
   - `S-65.md`: "Until then: switch the power off and on" is out of date.

## What holds

- **The request.** Tags 0x0003_8002 and 0x0003_0047 are right. The set request is 12 bytes (id, rate, turbo) and its answer 8. The message is 9 words, 36 bytes, with an end tag. (Looked up, and compared with the code.)
- **The clock's id.** 13 (0xd) is right for the BCM2712 by r9's sheet and by the board. The wiki calls 0xd "M2MC", not HDMI.
- **Refusals.** A bad overall code and an unanswered tag both become errors. A clock that doesn't exist gives rate 0, which `get_clock` then catches.
- **Buffer and cache.** The buffer is a page of its own, so it is aligned to 16 bytes. It is mapped as device memory, with a barrier before the send and before the read. The length need not be a multiple of 16.
- **Locking.** The calls come only from `hdmi::init` in boot, before the other CPUs start. That fits the lock's comment.
- **Order.** No HDMI register is touched before `start_clock` succeeds.
- **A board whose firmware set a rate.** Nothing changes: two questions, then return. A running clock is never lowered.
- **Pi 4 and 400.** This code never runs there. `hdmi::init` returns unless `display::port()` finds the BCM2712's scaler. So the change concerns the 500 family, and a Pi 5 only if its scaler has the D0 id.
- **No HDMI connected.** Without a running scaler channel that shows the framebuffer, nothing is asked or set. If the firmware does run one with no display, the clock may now be set where it was refused before. The measured rate is then the only guard before the first register read.
- **The rate.** 648 MHz is what the board showed at 1080p60 (sheet, step A1), and S-65 names it as the rate after a cold start. The driver takes whatever size the firmware chose. By the sheet's 1% rule, 4K at 60 Hz (594 MHz) needs about 600 MHz, so 648 MHz covers it and all smaller sizes. That is my arithmetic, not a trial.
- **Errors.** Each one ends in `sound: none: ...` and boot goes on. No picture code was changed. A failed "turn on" no longer stops early, which is right, as the later checks decide.
- **Rules.** No inline comments, issue numbers or `cfg`s in the new code. `CORE_RATE` is explained. I see no workaround: the kernel asks the firmware for what it left out, and checks it.

## Not checked

- I built nothing and ran no tests, clippy or virtual machine.
- The board's result is from S-65.md: one start with the rate, two without. One success is thin proof.
- Port 1, sizes other than 1080p60, a start without a display, and a Pi 5 are untried as far as I found.
- Whether the firmware picks another rate than 648 MHz at 4K after a cold start.
- Whether setting the clock under a live picture makes it flicker. S-65.md doesn't say.

## What was done about it

2026-12-30, with the merge into integrate8, by the session that merged and not by the author of the change:

- 1: the comment is corrected; the word sent is the same. 2: the sheet has the tag and what the board showed. 6: S-65 no longer says "until then".
- 3 to 5 and the rest of 6 are left to who has the board next: a rate that the firmware lowers is taken as it is, and the clock isn't measured before it is set.
- The reader wrote no code, and won't for this driver, because of the two comments of Linux that a search showed.
