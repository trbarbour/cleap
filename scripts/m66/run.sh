#!/usr/bin/env bash
# Step M66 (doc/TASK-LEAN-AFTER-726.md): the measurement behind doc/reports/REPORT-M66.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m66/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m66)
python3 -B "$here/cases.py" "$out"
m66=$here/.lake/build/bin/m66
for set in m33 m45 parts thousands scaled long stretched; do
  for k in 1 2 3; do
    ways="old 64 1000000000"
    [ $k = 2 ] && ways="1000000000 64 old"
    for way in $ways; do "$m66" "$out/$set.in" "$way" > "$out/$set.$way.$k"; done
  done
  for way in 4 8 16 32 128; do "$m66" "$out/$set.in" "$way" > "$out/$set.$way.1"; done
  "$m66" "$out/$set.in" sums > "$out/$set.sums"
done
python3 -B "$here/summary.py" "$out"
