# Review: two checks of windows and menus that failed under load

Commit 9331072, by an agent that did not write it (claude-opus-5-6), 2026-12-30. Verdict: merge, no blockers. The changes made after it were tested, not reviewed again.

| # | Finding | What was done |
|---|---|---|
| 1 | The check of a refused menu passes when the menu isn't refused, as its own clicks end the menu; older than the commit | It waits without a click; a script whose menu is accepted fails it now |
| 2 | The list of windows has four files that are no windows | Left out |
| 3 | One message for two causes, without what the script said | It says that |
| 4 | `check_text` may take an old frame for the text that is scrolled back; read only | Left: the old frame and the new are the same, and it can't fail wrongly |
| 5 | Unclear wording | Changed |

It got the first failure by leaving out one wait. The second it explains from the code by a lost click, but neither the log nor a run shows that, and one lost by r9 itself
would now be hidden if it is rare. Not checked: raspi4b, the other architectures, the load that led to the failures.
