#!/bin/sh
# Parallel stress: repeat a boot check with a bounded number running at once.
#
# The serial stress.sh is the source of truth and is left untouched; this is an
# opt-in fast path for a relatively idle host.  Measured on a 32-core idle host
# (see STATUS-REPORT-2026-12-31.md): virt-selftest is ~67 s a boot; 6 concurrent
# boots pass 6/6 in ~85 s (~4.7x) and 8 pass 8/8 in ~86 s (~6.2x), but 12 all hit
# the 90 s per-boot limit because each QEMU wants -smp 4 and 32/12 < 4 cores each.
# The safe ceiling is therefore ~cores/4, and 6 is a safe default with margin.
#
# usage: stress-par.sh <machine> <count> <dir> [jobs]
#   jobs defaults to $STRESS_JOBS, else 6.  Capped by a busy-host guard below.
#
# Failures are logged exactly as stress.sh logs them: the console goes to
# <dir>/<machine>-<i>.log and the check's output to <dir>/<machine>-<i>.out.
set -u
machine=${1:?machine}; count=${2:?count}; dir=${3:?dir}; jobs=${4:-${STRESS_JOBS:-6}}
root=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$dir"

# Busy-host guard: gate.sh found parallel boots flaky "on a busy host".  If the
# 1-minute load already exceeds the core count, drop to a low concurrency rather
# than risk timing-sensitive typed-input failures.
ncores=$(nproc 2>/dev/null || grep -c ^processor /proc/cpuinfo)
load1=$(awk '{print $1}' /proc/loadavg)
if awk -v l="$load1" -v c="$ncores" 'BEGIN{exit !(l>c)}'; then
    echo "stress-par: host busy (load $load1 over $ncores cores); capping to 2 jobs" >&2
    jobs=2
fi
# Never exceed the measured safe ceiling of cores/4, and at least 1.
ceiling=$((ncores / 4)); [ "$ceiling" -lt 1 ] && ceiling=1
[ "$jobs" -gt "$ceiling" ] && jobs=$ceiling
[ "$jobs" -lt 1 ] && jobs=1

echo "stress-par $machine: $count boots, $jobs at a time (host load $load1, $ncores cores)"

i=0
while [ $i -lt "$count" ]; do
    # Throttle: wait until fewer than $jobs boots are alive (PID-file semaphore,
    # no job control needed, works under dash).
    while :; do
        alive=0
        for pf in "$dir"/.sp-*.pid; do
            [ -e "$pf" ] || continue
            pid=$(cat "$pf" 2>/dev/null) || { rm -f "$pf"; continue; }
            if kill -0 "$pid" 2>/dev/null; then alive=$((alive + 1)); else rm -f "$pf"; fi
        done
        [ "$alive" -lt "$jobs" ] && break
        sleep 0.2
    done
    i=$((i + 1))
    (
        if KEEP_LOG="$dir/$machine-$i.log" "$root/spike/boot-check.sh" "$machine" \
                >"$dir/.sp-out-$i" 2>&1; then
            rm -f "$dir/$machine-$i.log"
            echo ok >"$dir/.sp-st-$i"
        else
            cp "$dir/.sp-out-$i" "$dir/$machine-$i.out"
            echo fail >"$dir/.sp-st-$i"
        fi
        rm -f "$dir/.sp-out-$i"
    ) &
    echo $! >"$dir/.sp-$i.pid"
done
wait

ok=0
for sf in "$dir"/.sp-st-*; do
    [ -e "$sf" ] || continue
    [ "$(cat "$sf")" = ok ] && ok=$((ok + 1))
    rm -f "$sf"
done
rm -f "$dir"/.sp-*.pid
echo "stress-par $machine: $ok/$count"
[ "$ok" -eq "$count" ]