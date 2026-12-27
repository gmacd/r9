#!/bin/sh
# Run the local model on a subtask.
# usage: agent.sh impl|fix|review <milestone> <task> [extra instruction]
# e.g.   agent.sh impl M1 T2
set -u
role=$1; m=$2; t=$3; extra=${4:-}
cd "$(dirname "$0")/.."
model=${SPIKE_MODEL:-llama-local/qwen-4}
branch=$(git branch --show-current)
common="This is subtask $m-$t of the r9 spike, in this git worktree on branch $branch. Read spike/PROCESS.md (the 'Code rules' bind you), then the '$t' section of spike/milestones/$m.md and the issue files under spike/issues/ that it names."
never="This is a clean-room branch: never read, show, diff, grep or copy from any other git branch, remote, tag, stash or older commit (no git show/log -p/checkout/cat-file of anything but HEAD and the working tree), and never copy code from another project. Write new code yourself. Do not git commit, do not switch branches, and do not edit anything under spike/ except files in spike/boot-expect/."
case "$role" in
impl)
    prompt="You are the IMPLEMENTER. $common Do what the brief lists under 'Do', and nothing it lists under 'Don't'. Keep the change as small as it can be. No inline comments in new code. Run spike/gate.sh and fix things until it prints 'gate: ok'. $never End with a short summary of what you changed, anything in the brief you could not do and why, and the last two lines of the gate output. $extra" ;;
fix)
    prompt="You are the IMPLEMENTER, in a later round. $common Then read the review in spike/reviews/$m-$t.md. Fix every finding marked BLOCKER. Planner's rulings on the rest: $extra Change nothing else. No inline comments in new code. Run spike/gate.sh until it prints 'gate: ok'. $never End with a short summary and the last two lines of the gate output." ;;
review)
    prompt="You are the REVIEWER. You did not write this change. $common The change under review is the working-tree diff against HEAD: run 'git status' and 'git diff HEAD'. Review it hard as a kernel reviewer: correctness, locking, reentrancy and interrupt masking, behaviour with several CPUs, soundness of every unsafe block, the interface offered to callers, tests that would actually catch a regression, whether the brief was met and nothing outside it was changed, and the code rules. Run spike/gate.sh yourself. Do NOT modify any source file. Write the review to spike/reviews/$m-$t.md (append a '## Round N' section if the file exists): a one-paragraph summary; numbered findings, each marked BLOCKER or NOTE, with file:line, the problem and a concrete fix; and a last line 'Verdict: approve' or 'Verdict: changes requested'. Raise only findings you verified by reading the code. Be concise. $extra" ;;
*) echo "usage: agent.sh impl|fix|review M<n> T<k> [extra]" >&2; exit 2 ;;
esac
git add -N . 2>/dev/null
# Short provider timeouts: opencode's defaults wait 5 minutes for headers
# and 15 between chunks, four times over, when the model server stalls.
# The override is read only by a private server, hence --standalone.
cfg=$(mktemp "${TMPDIR:-/tmp}/spike-opencode.XXXXXX")
python3 -I - "$cfg" "${model%%/*}" <<'PY' || exit 1
import json, os, sys
out, provider = sys.argv[1], sys.argv[2]
base = os.environ.get("OPENCODE_CONFIG") or os.path.expanduser("~/.config/opencode/opencode.json")
config = json.load(open(base))
settings = config["providers"][provider].setdefault("settings", {})
settings["headerTimeout"] = int(os.environ.get("SPIKE_HEADER_TIMEOUT_MS", "180000"))
settings["chunkTimeout"] = int(os.environ.get("SPIKE_CHUNK_TIMEOUT_MS", "90000"))
json.dump(config, open(out, "w"))
PY
OPENCODE_CONFIG=$cfg opencode run --standalone --auto -m "$model" --title "$m-$t $role" "$prompt"
status=$?
rm -f "$cfg"
exit $status
