#!/usr/bin/env bash
# Step M30 (doc/TASK-LEAN-AFTER-562.md): the measurement behind doc/reports/REPORT-M30.md. Outside the build and CI.
#   scripts/m30/run.sh DIR [--z3] [--write]
# writes the requests DIR/*.in and the runs DIR/*.out, checks them without Lean and prints the counts. Seconds, after `lake build`. The systems come
# from fixed seeds, so all but the times is the same in each run, and the known requests must agree with found.tsv (`--write` writes it).
# `M30_REQUESTS=DIR/known.in lake lean Replay.lean` in this directory then has Lean's kernel check each derivation of found.tsv.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
(cd "$here" && lake build m30)
python3 -B "$here/cases.py" "$out"
for set in known permuted neighbours fresh wide; do "$here/.lake/build/bin/m30" "$out/$set.in" > "$out/$set.out"; done
python3 -B "$here/summary.py" "$out" "$@"
