#!/bin/sh
# Make a kernel without frame records, to compare `selftest cost` with on the board (decision 92).
# usage: no-records.sh [remove]
# It is this commit in a worktree of its own, target/no-records, with one flag of the compiler and
# the checks that want it taken out.  A panic there prints no useful stack.
set -eu
cd "$(dirname "$0")/.."
dir=target/no-records
if [ "${1:-}" = remove ]; then
    git worktree remove --force "$dir"
    exit
fi
git worktree add --detach "$dir" HEAD
cd "$dir"
config=aarch64/lib/config_default.toml
main=xtask/src/main.rs
sed -i 's/"-Cforce-frame-pointers=non-leaf", //' "$config"
sed -i -e '/records::check(&text, &records::KERNEL)?;/d' -e 's/frames::check(&text)?;//' "$main"
if [ "$(git diff --numstat | cut -f 2,3 | tr -s '\t\n' '  ')" != "1 $config 2 $main " ]; then
    echo "no-records: the flag or the checks are not where they were" >&2
    exit 1
fi
cargo xtask dist --arch aarch64
echo "no-records: made in $dir"
