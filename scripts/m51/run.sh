#!/usr/bin/env bash
# Step M51 (doc/TASK-LEAN-AFTER-654.md): the measurement behind doc/reports/REPORT-M51.md. Outside the build and CI.
#   scripts/m51/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts, after `lake build`. The systems come from fixed seeds, so all but
# the times is the same in each run. PROTOCOL.md says what is compared.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m51)
for step in m30 m34 m41 m51; do python3 -B "$here/../$step/cases.py" "$out"; done
m51=$here/.lake/build/bin/m51
for set in known permuted neighbours fresh wide new small coupled wider near small2 coupled2 wide2 wider2 near2 crowded; do
  "$m51" "$out/$set.in" m41 60 0 > "$out/$set.m41-60.1"
  "$m51" "$out/$set.in" both 60 100 > "$out/$set.short-60.1"
  for k in 1 2 3; do
    order="off-30 both-30 off-60 dominance-60 evict-60 both-60 off-100 dominance-100 evict-100 both-100"
    [ $k = 2 ] && order="both-100 evict-100 dominance-100 off-100 both-60 evict-60 dominance-60 off-60 both-30 off-30"
    for run in $order; do "$m51" "$out/$set.in" "${run%-*}" "${run#*-}" 1000 > "$out/$set.$run.$k"; done
  done
done
python3 -B "$here/summary.py" "$out"
