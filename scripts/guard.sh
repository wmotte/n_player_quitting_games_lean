#!/bin/zsh
# Usage: [GUARD_CAP_GIB=N] scripts/guard.sh NAME TIMEOUT_S CMD...
# Guarded single-tree wrapper for Lean builds:
# single-threaded environment, RSS of the whole process tree (any depth)
# sampled every second, TERM then KILL after 5 s above the 10 GiB cap or past
# the hard timeout. Permanent logs: logs/NAME.{out,err,closure}.
set -u
name=$1; tmo=$2; shift 2
D="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$D/logs"
export PATH="$HOME/.elan/bin:$PATH"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
CAP_KB=$(( ${GUARD_CAP_GIB:-10} * 1024 * 1024 ))  # concurrent trees must split the 10 GiB budget
tree() { local p=$1; echo $p; for c in $(pgrep -P $p); do tree $c; done; }
start=$(date +%s)
/usr/bin/time -l "$@" > "$D/logs/$name.out" 2> "$D/logs/$name.err" &
tpid=$!
peak=0; killed=none
while kill -0 $tpid 2>/dev/null; do
  pids=($(tree $tpid))
  tot=0
  for p in $pids; do r=$(ps -o rss= -p $p 2>/dev/null | tr -d ' '); [[ -n "$r" ]] && tot=$((tot+r)); done
  (( tot > peak )) && peak=$tot
  now=$(date +%s)
  if (( tot > CAP_KB )) || (( now - start > tmo )); then
    (( tot > CAP_KB )) && killed=rss || killed=timeout
    for p in $pids; do kill -TERM $p 2>/dev/null; done; sleep 5
    for p in $pids; do kill -KILL $p 2>/dev/null; done
  fi
  sleep 1
done
wait $tpid; rc=$?
end=$(date +%s)
echo "rc=$rc" >> "$D/logs/$name.err"
printf 'name=%s rc=%s wall_s=%s sampled_peak_rss_kb=%s killed=%s timeout_s=%s cmd=%s\n' "$name" "$rc" "$((end-start))" "$peak" "$killed" "$tmo" "$*" > "$D/logs/$name.closure"
cat "$D/logs/$name.closure"
exit $rc
