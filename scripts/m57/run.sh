#!/usr/bin/env bash
# Step M57 (doc/TASK-LEAN-AFTER-692.md): the measurement behind doc/reports/REPORT-M57.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m57/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m57)
python3 -B "$here/cases.py" "$out"
m57=$here/.lake/build/bin/m57
for set in m33 m45 thousands scaled; do
  for k in 1 2 3; do
    ways="old 16 32 48 64 128"
    [ $k = 2 ] && ways="128 64 48 32 16 old"
    for way in $ways; do "$m57" "$out/$set.in" "$way" > "$out/$set.$way.$k"; done
  done
  "$m57" "$out/$set.in" sizes > "$out/$set.sizes"
done
for digits in 128 1000000; do "$m57" "$out/long.in" corner $digits > "$out/long.$digits"; done
python3 -B "$here/summary.py" "$out"
