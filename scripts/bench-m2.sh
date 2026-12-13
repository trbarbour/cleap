#!/usr/bin/env bash
# M2 (doc/TASK.md): each run in its own process, so peak RSS is per variant.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build bench >/dev/null
B=.lake/build/bin/bench
"$B" m2-header
for k in ${@:-4 6 8 10 12 14}; do
  for rep in core susp thunk; do
    "$B" m2 "$rep" "$k"
  done
done
