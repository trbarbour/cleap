#!/usr/bin/env bash
# Step M34 (doc/TASK-LEAN-AFTER-588.md): the measurement behind doc/reports/REPORT-M34.md. Outside the build and CI.
#   scripts/m34/run.sh DIR [--z3] [--write]
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. About a minute, after `lake build`. The systems come from
# fixed seeds, so all but the times is the same in each run, and the trees with splits must agree with gained.tsv (`--write` writes it).
# `lake lean Replay.lean` in this directory then has Lean's kernel check each of those trees.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
(cd "$here" && lake build m34)
python3 -B "$here/../m30/cases.py" "$out"
python3 -B "$here/cases.py" "$out"
m34=$here/.lake/build/bin/m34
for set in known permuted neighbours fresh wide new small coupled wider; do
  for splits in 0 1 20; do "$m34" "$out/$set.in" "$splits" 2000 > "$out/$set.$splits"; done
done
python3 -B "$here/summary.py" "$out" "$@"
"$m34" "$out/single.in" 0 2000 > "$out/single.out"
python3 -B "$here/single.py" "$out"
