#!/bin/sh
# Repeat a boot check and keep the console log of every failure.
# usage: stress.sh <machine> <count> <dir>
set -u
machine=${1:?machine}; count=${2:?count}; dir=${3:?dir}
root=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$dir"
ok=0; i=0
while [ $i -lt "$count" ]; do
    i=$((i + 1))
    if KEEP_LOG="$dir/$machine-$i.log" "$root/spike/boot-check.sh" "$machine" >"$dir/out" 2>&1; then
        ok=$((ok + 1)); rm -f "$dir/$machine-$i.log"
    else
        cp "$dir/out" "$dir/$machine-$i.out"
    fi
done
rm -f "$dir/out"
echo "stress $machine: $ok/$count"
