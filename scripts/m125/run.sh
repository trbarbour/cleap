#!/usr/bin/env bash
# Step M125 (doc/TASK-LEAN-AFTER-976.md): the measurement behind doc/reports/REPORT-M125.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m125/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times and the memory is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m125)
python3 -B "$here/cases.py" "$out"
m125="$here/.lake/build/bin/m125"
for set in fresh unit sparse difference mixed later; do
  for kind in edit grow; do
    "$m125" trace "$out/$set.$kind" > "$out/$set.$kind.trace"
    "$m125" "$out/$set.$kind" 5 > "$out/$set.$kind.times"
  done
  for way in nothing eager lazy; do "$m125" hold "$out/$set.edit" "$way" 20; done > "$out/$set.held"
done
python3 -B "$here/lazy.py" "$out"
