#!/bin/sh
# Check that files outlast a loss of power, on an SD card under QEMU's raspi4b.
# usage: power-check.sh [cuts [cards]]
# A machine runs `powertest write`, which replaces files with four programs and says when each is
# done, and QEMU is killed at a moment that chance gives, or, every other time, at the next write
# after that.  The next start repairs the card, and
# `powertest check` must find every file whole, and none older than what was said to be done.  There
# are 20 cuts, or as many as the first argument says, spread over 4 cards that are used at once.
# Before each cut a file is given the name that it has in the middle of a replacement, and must have
# its own again after the start.  Another gets the mark and the name of an unfinished one, and must
# be gone.
# At the end `cargo xtask fsck` must find each card in order.
# What QEMU has written stays when it is killed, in the order it was written, as on a card that is
# told of each write.  What a card does with a write that the power cuts is not tried.
set -u
cuts=${1:-20}
cards=${2:-4}
cd "$(dirname "$0")/.." || exit 1
. spike/room.sh
dir=$(mktemp -d)
trap 'kill -9 $(cat "$dir"/pid.* 2>/dev/null) 2>/dev/null; rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT PIPE TERM
cp target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz "$dir/kernel.gz" || exit 1
args=$(cargo xtask qemu-args --arch aarch64 --machine raspi4b --no-windows 2>/dev/null) ||
    { echo "power-check: no arguments"; exit 1; }
cargo xtask mkfs --part fs "$dir/card" 16M >/dev/null 2>&1 || { echo "power-check: no image"; exit 1; }

# Everything for the card $1, which has $2 cuts.
card() {
    log="$dir/log.$1" pid=
    : >"$dir/said.$1"
    n=0
    while [ $n -le "$2" ]; do
        : >"$log"
        rm -f "$dir/keys.$1"
        mkfifo "$dir/keys.$1"
        # shellcheck disable=SC2086
        qemu-system-aarch64 $args -drive "if=sd,format=raw,file=$dir/card.$1" -display none \
            -monitor none -kernel "$dir/kernel.gz" <"$dir/keys.$1" >"$log" 2>&1 &
        pid=$!
        echo $pid >"$dir/pid.$1"
        exec 3>"$dir/keys.$1"
        await "init: starting rc" || return 1
        if [ $n -gt 0 ]; then
            echo "powertest check; echo check^ed" >&3
            await "checked" || return 1
            compare "$1" || return 1
            echo "cat \$home/cut && rm -f \$home/cut && ! test -e \$home/cut.~1.2 && echo re^moved" >&3
            await "put aside" || return 1
            await "removed" || return 1
        fi
        if [ $n -lt "$2" ]; then
            echo "echo put a^side >\$home/cut; mv \$home/cut \$home/cut.~old" >&3
            echo "echo x >\$home/cut.~1.2; chmod +t \$home/cut.~1.2; powertest write" >&3
            await "^mv [0-9.]* is on the disk" || return 1
            sleep "$(awk -v seed="$(od -An -N4 -tu4 /dev/urandom)" 'BEGIN { srand(seed); print 3 * rand() }')"
            [ $((n % 2)) = 0 ] || await_write "$dir/card.$1"
        fi
        kill -9 $pid
        wait $pid 2>/dev/null
        exec 3>&-
        cp "$log" "$dir/before.$1"
        n=$((n + 1))
    done
    found=$(cargo -q xtask fsck "$dir/card.$1" 2>&1) || { wrong "$found"; return 1; }
}

# Wait until the file $1 is written to, for a few seconds at most.
await_write() {
    was=$(stat -c %y "$1")
    tries=0
    while [ "$(stat -c %y "$1")" = "$was" ] && [ $tries -lt 2000 ]; do
        tries=$((tries + 1))
    done
}

wrong() {
    echo "$1"
    echo "---- the start before ----"
    tail -n 12 "$dir/before.$card" 2>/dev/null
    echo "---- this one ----"
    tail -n 40 "$log"
}

await() {
    i=0
    until tr -d '\r' <"$log" | grep -q -e "$1\$"; do
        grep -qi panic "$log" && { wrong "panic"; return 1; }
        kill -0 $pid 2>/dev/null || { wrong "QEMU ended"; return 1; }
        [ $i -lt 600 ] || { wrong "missing: $1"; return 1; }
        sleep 0.1
        i=$((i + 1))
    done
}

# Compare what the check of this start says with what was said before the cut.
compare() {
    for file in cp ed sort mv; do
        done=$(tr -d '\r' <"$dir/before.$1" | sed -n "s/^\(% \)*$file \([0-9.]*\) is on the disk\$/\2/p" | tail -n 1)
        now=$(tr -d '\r' <"$log" | sed -n "s/^\(% \)*$file \([0-9.]*\) is whole\$/\2/p")
        [ -n "$done" ] && [ -n "$now" ] || { wrong "$file: $done was done, and is not whole"; return 1; }
        [ "$(printf '%s\n' "$done" "$now" | sort -V | tail -n 1)" = "$now" ] ||
            { wrong "$file: $done was done, and it is $now"; return 1; }
        [ "$done" = "$now" ] || echo "newer" >>"$dir/said.$1"
    done
    grep -a "repaired\|data: the old one\|data.*: removed" "$log" >>"$dir/said.$1"
    return 0
}

jobs=
card=0
while [ $card -lt "$cards" ]; do
    cp "$dir/card" "$dir/card.$card"
    card "$card" $(((cuts + card) / cards)) >"$dir/out.$card" 2>&1 &
    jobs="$jobs $!"
    card=$((card + 1))
done
card=0
failed=0
for job in $jobs; do
    wait "$job" || { failed=1; echo "power-check: card $card:"; cat "$dir/out.$card"; }
    card=$((card + 1))
done
[ $failed = 0 ] || exit 1
count() { cat "$dir"/said.* | grep -c "$1"; }
echo "power-check: ok, $cuts cuts, $(count repaired) needed a repair, $(count "the old one") files" \
    "were given their names back, $(count removed) unfinished ones were removed," \
    "$(count newer) were newer than what was said"
