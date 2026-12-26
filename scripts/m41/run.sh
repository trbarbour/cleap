#!/usr/bin/env bash
# Step M41 (doc/TASK-LEAN-AFTER-625.md): the measurement behind doc/reports/REPORT-M41.md. Outside the build and CI.
#   scripts/m41/run.sh DIR [--z3] [--write]
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. About six minutes, after `lake build`. The systems come from fixed
# seeds, so all but the times is the same in each run, and the derivations must agree with gained.tsv
# (`--write` writes it). Each finder runs three times, the second time in the reverse order.
# `lake lean Replay.lean` in this directory then has Lean's kernel check each of them.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
(cd "$here/../m34" && lake build m34)
(cd "$here" && lake build m41)
for step in m30 m34 m41; do python3 -B "$here/../$step/cases.py" "$out"; done
m34=$here/../m34/.lake/build/bin/m34
m41=$here/.lake/build/bin/m41
for set in known permuted neighbours fresh wide new small coupled wider near small2 coupled2 wide2 wider2; do
  for k in 1 2 3; do
    order="tree none lower pairs both more"
    [ $k = 2 ] && order="more both pairs lower none tree"
    for run in $order; do
      case $run in
        tree) "$m34" "$out/$set.in" 20 2000 ;;
        more) "$m41" "$out/$set.in" both 100 ;;
        *) "$m41" "$out/$set.in" "$run" 60 ;;
      esac > "$out/$set.$run.$k"
    done
  done
done
python3 -B "$here/summary.py" "$out" "$@"
