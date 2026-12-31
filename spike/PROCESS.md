# Process

## Roles

- **Planner** (Claude Code, Fable): plans milestones, writes subtask briefs,
  adjudicates reviews, merges.
- **Implementer** (opencode, `llama-local/qwen-4`): one subtask per session.
- **Reviewer**: a fresh session that did not write the change.
- Escalation when a subtask fails two rounds: Claude Opus, then Fable. Opus
  agents may also implement subtasks in parallel worktrees. The local GPU
  runs one session at a time.

## A subtask

1. The planner writes the brief in the milestone file: goal, files, interface,
   acceptance checks, what is out of scope.
2. The implementer works on a branch `spike/m<n>-t<k>-<name>` cut from
   `r9-spike1`.
3. `spike/gate.sh` must pass.
4. The reviewer reads the diff against the brief and writes
   `reviews/M<n>-T<k>.md`: findings, each marked blocker or note, and a
   verdict.
5. Blockers go back to the implementer. Notes become `S-n` issues or are
   dropped, the planner decides.
6. When implementer and reviewer agree and the gate is clean, the planner
   merges to `r9-spike1` as one commit, or a few if that reads better.
7. The planner then rereads the remaining subtasks of the milestone and
   adjusts them.

## Gate

`spike/gate.sh` runs: `cargo fmt --check`, aarch64 build and clippy, a build of x86_64 and
riscv64, `cargo xtask test`, and the QEMU boot check for each supported
machine.
It ends with `card-check.sh`, which leaves a kernel in `target` that has only a core of programs in
memory: run `xtask dist` before measuring or checking anything else.

## Code rules

- Clean room: nothing is read or copied from another branch, remote, stash
  or older commit of this repository, nor from another project. An agent
  that does so has its change rejected. The exceptions are Plan 9, 9front and Linux, below.
- **From a reference document, never from the code.** Graham's rule of 2026-12-30, for every area, debugging
  and networking too. Plan 9, 9front and Linux are in `~/code/r9/plan9`, `~/code/r9/9front` and `~/code/r9/linux`,
  and Raspberry Pi's Linux in `~/code/r9/raspberrypi-linux`, which comes first for the board's hardware.
  First their manuals, papers and sources are read, and a document in `reference/` or `hardware/` says in our own
  words what they do, how a problem is solved and why, with registers, orders and times for hardware. Then
  r9's code is written from that document.
  - No code is copied or translated, neither are comments or tables, and the document has no excerpts and no
    internal names. It names the files that were read.
  - Linux, both trees, is under the GPL and r9 under MIT. So who read Linux for a document doesn't write the code from it, as in M11 and M13.
  - If the document leaves something open while the code is written, the document is completed first.
  - These trees are only read: nothing is changed, built or committed there.
- No inline comments in new code. A concise doc comment on a module,
  function or struct is fine. Existing comments stay, and are updated when
  the code under them changes. A `SAFETY:` comment on an unsafe block is
  allowed.
- New aarch64 code uses `asm!`, not the `aarch64-cpu` crate.
- No `Vec` by reflex: fixed arrays where the size is known.
- Few build `cfg`s: gate at one module.
- No workarounds: if the proper fix belongs to another subtask, reorder.
- Names are r9's own. Plan 9's observable behaviour is the reference, not
  its quirks.

## Commits

Subject under 70 characters, a short body saying why, then trailers:

    Harness: <claude-code | opencode>
    Model: <model id>
    Reviewed-by-model: <model id>

No `Signed-off-by`.

## Lessons

- An intermittent failure is escalated to Opus if the local model has
  reproduced it but not named a cause after thirty minutes.
- Code that writes ELR_EL1 or SPSR_EL1 runs with interrupts masked until
  the `eret`. Reviewers are asked to check this for any exception return.
- Boot stress finds races that timing can hit at a few percent. It does
  not find a state that needs a second contention, a kill or a failure to
  reach: M5-T3b passed 160 boots with four blockers in it. Changes to
  locking, interrupt state or the exit path are preferably reviewed by Opus,
  otherwise by a local model and each fix shows a test failing with the fix removed.
- Stress runs are for changes to scheduling, interrupts or locking: 120
  boots on `virt` and 40 on raspi4b, side by side. Other subtasks run the
  gate only. A fix round reruns stress only if it touched those areas.
- No check may assert a fixed time margin inside QEMU: a host stall looks
  the same as a kernel fault. Use order, not duration.
- Budgets: keep the Mac awake with `caffeinate`; check every 5 minutes;
  stop an implementer with no file written in 20 minutes or no gate pass
  in 45, and split or escalate; 15 minutes on one bug, then Opus; an
  Agent-tool subagent gets a time budget and a status request after 20
  minutes of silence.
- A trailer names a reviewer only after that review exists.
- qwen-4 has been sound on self-contained work (codecs, loaders, user
  programs) and weak on concurrency: on M5-T3b, T4 and T5a it took about
  50 minutes and review then found four to six blockers, which an Opus
  fix round cleared in 9 to 15 minutes. Subtasks that are mostly locking
  or object lifetimes preferably go to Opus for implementation, otherwise
  to a local model, with a different Opus agent and qwen-4 reviewing;
  qwen-4 keeps the rest.
- A host test that passes or fails by test order is a gate flake: when a
  gate fails in a test the subtask did not touch, run the suite many
  times before blaming the change.
- **A format someone else defined is checked against their document.**
  The 9P message codec passed 28 tests and its gate while wrong in six
  ways, because its "hand-written" bytes came from the same memory as
  the code. Before a subtask that implements a published format or
  protocol, the planner fetches the specification into
  `spike/reference/` and the brief names it; byte tests are written
  from that sheet.

