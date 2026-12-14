#!/bin/zsh
# Build the library one module at a time under the guard.
# A bare `lake build` elaborates independent modules in parallel; one
# elaboration of the root peaks near 6 GiB, so several at once would exceed a
# 10 GiB memory budget.
# Usage: [GUARD_CAP_GIB=N] scripts/build.sh [TIMEOUT_PER_MODULE_S]
set -u
cd "$(dirname "$0")/.."
tmo=${1:-3600}
mods=($(sed -n 's/^import //p' Sublevel.lean))
# every source file must be reachable from the root
for f in $(find Sublevel -name '*.lean' | sort); do
  m=${${f%.lean}//\//.}
  if ! grep -qx "import $m" Sublevel.lean; then
    echo "not imported by Sublevel.lean: $m"; exit 2
  fi
done
for m in $mods; do
  scripts/guard.sh "build_${m//./_}" $tmo lake build $m || { echo "FAILED: $m"; exit 1; }
done
scripts/guard.sh build_root $tmo lake build Sublevel
