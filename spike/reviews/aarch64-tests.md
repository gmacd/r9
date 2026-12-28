# Review: `cargo xtask test` runs the aarch64 crate's tests on other hosts

Reviewer: a claude-opus-5-6 agent that did not write the change, on e19feae, without editing
it. The fixes after it, in dc44d15, had no second look.

## Verdict: merge

On an x86-64 host the tests really run, under QEMU's user mode emulation. No blocker.

## Findings

1. Note, fixed: `--miri` skipped these tests without a word. It says so now. Whether Miri can
   run them for another architecture wasn't tried.
2. Note, written down: the variables win over a linker or runner in a cargo config file. The error
   names them, for hosts that aren't Debian or Ubuntu.
3. Note, fixed: a variable that is set but empty counted as set.
4. Note, fixed: the C library is only recommended by the compiler's package, so the error
   names its package too.
5. Note, open: `pcie::tests::the_link_and_rp1_have_a_time_limit` takes about a minute there by
   itself, and so lengthens every gate.
6. Note, fixed: HANDOVER.md names the packages.

## Breaks

6 of 13 were caught by `xtask`'s unit tests. The choice of host is a function with a test since
then. Not caught still: `TestStep::run` not using what that function says, or not passing the
variables on.
