#!/usr/bin/env bash
# Step M133 (doc/TASK-LEAN-AFTER-1017.md): the measurement behind doc/reports/REPORT-M133.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m133/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m133)
python3 -B "$here/cases.py" "$out"
for facts in 60 15; do
  for set in near near2 crowded; do "$here/.lake/build/bin/m133" "$out/$set.in" "$facts" 5 all > "$out/$set.$facts"; done
  for set in coupled small units twos nines sixties; do "$here/.lake/build/bin/m133" "$out/$set.in" "$facts" 5 one > "$out/$set.$facts"; done
done
python3 -B "$here/first.py" "$out"
