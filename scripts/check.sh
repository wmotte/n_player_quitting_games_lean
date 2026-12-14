#!/bin/zsh
# Check one file under the guard with `lean` directly (no `lake env` in the
# process tree, which itself holds about 0.6 GB). Its imports must be built.
# Usage: [GUARD_CAP_GIB=N] scripts/check.sh NAME FILE [TIMEOUT_S]
set -u
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
lp=$(lake env printenv LEAN_PATH)
scripts/guard.sh "$1" "${3:-1800}" env LEAN_PATH="$lp" lean "$2"
