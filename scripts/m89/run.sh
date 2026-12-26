#!/usr/bin/env bash
# Step M89 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M89.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m89/run.sh DIR    after `lake build`. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m89)
python3 -B "$here/check.py" cases "$out"
sets="m52.known m52.fresh m52.unit m52.sparse m52.difference m52.held m53.known m53.fresh m53.wide m53.held"
for set in $sets; do "$here/.lake/build/bin/m89" replies "${set%%.*}" "$out/$set.in" 200 > "$out/$set.out"; done
python3 -B "$here/check.py" replies "$out" 200
# The times: nothing else runs now.
for set in $sets; do "$here/.lake/build/bin/m89" times "${set%%.*}" "$out/$set.in" 200 5 > "$out/$set.times"; done
python3 -B "$here/check.py" times "$out"
