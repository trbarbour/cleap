#!/usr/bin/env bash
# Step M80 (doc/TASK-LEAN-AFTER-754.md): the measurement behind doc/reports/REPORT-M80.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m80/run.sh DIR    after `lake build`. About 20 minutes. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m80)
for step in m30 m34 m41 m51 m80; do python3 -B "$here/../$step/cases.py" "$out"; done
m80=$here/.lake/build/bin/m80
for set in known permuted neighbours fresh wide new small coupled wider near small2 coupled2 wide2 wider2 near2 crowded crowded2; do
  for k in 1 2 3; do
    order="dominance-15 joint-15 later-15 dominance-30 joint-30 later-30 dominance-60 m51-60 pairs-60 joint-60 later-60"
    [ $k = 2 ] && order="later-60 joint-60 pairs-60 m51-60 dominance-60 later-30 joint-30 dominance-30 later-15 joint-15 dominance-15"
    for run in $order; do "$m80" run "$out/$set.in" "${run%-*}" "${run#*-}" > "$out/$set.$run.$k"; done
  done
  for way in pairs joint later; do "$m80" evidence "$out/$set.in" "$way" 60 > "$out/$set.$way.evidence"; done
done
python3 -B "$here/summary.py" "$out"
