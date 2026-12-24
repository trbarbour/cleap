#!/usr/bin/env bash
# Step M15 (doc/TASK-LEAN-AFTER-451.md, M15.3): the measurement behind doc/reports/REPORT-M15.md. Outside the build and CI.
#   scripts/m15/run.sh DIR [--write]    writes DIR/SET.FROM.part, prints the counts and compares them with residual.tsv
# Run it after `lake build`. It takes about half a minute on 4 cores. The systems come from fixed seeds, so all but the times is the same in each run.
# Then: `python3 scripts/m15/check.py DIR --z3` checks the outcomes again without Lean, and `scripts/m15/replay.sh DIR` proves
# each exclusion in Lean's kernel and times it.
set -euo pipefail
out=$1; shift
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
(cd "$here" && lake build m15)
for set in A B C; do
  size=20000; [ "$set" != C ] || size=10000
  for ((from = 0; from < size; from += 2500)); do echo "$set $from 2500"; done
done | xargs -P 4 -L 1 sh -c '"$0" base "$2" "$3" "$4" > "$1/$2.$3.part"' "$here/.lake/build/bin/m15" "$out"
python3 "$here/summary.py" "$out" "$@"
