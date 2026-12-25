#!/usr/bin/env bash
# Step M40 (doc/TASK-LEAN-AFTER-625.md): the measurement behind doc/reports/REPORT-M40.md. Outside the build and CI.
#   scripts/m40/run.sh DIR [--z3] [--write]
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. About three minutes after `lake build`, on a machine that does
# nothing else. The systems come from fixed seeds, so all but the times is the same in each run. With `--z3` (z3-solver 5.5.0) the lines must be those of
# recovered.tsv (`--write` writes it). `M40_DIR=DIR lake lean Replay.lean` in this directory then has Lean's kernel check every result.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
(cd "$here" && lake build m40)
python3 -B "$here/../m30/cases.py" "$out"
python3 -B "$here/../m34/cases.py" "$out"
python3 -B "$here/cases.py" "$out"
m40=$here/.lake/build/bin/m40
for set in known permuted neighbours fresh wide new small coupled wider far; do
  "$m40" replay "$out/$set.in" > "$out/$set.replay"
  "$m40" dropped "$out/$set.in" > "$out/$set.dropped"
  "$m40" time "$out/$set.in" 7 > "$out/$set.time"
done
python3 -B "$here/summary.py" "$out" "$@"
