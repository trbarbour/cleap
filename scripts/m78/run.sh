#!/usr/bin/env bash
# Step M78 (doc/TASK-LEAN-AFTER-754.md): the measurement behind doc/reports/REPORT-M78.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m78/run.sh DIR    after `lake build`. A few minutes. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m78)
python3 -B "$here/../m35/cases.py" "$out"
python3 -B "$here/compare.py" change "$out"
for set in known fresh unit sparse difference; do
  for file in "$set" "$set.moved"; do "$here/.lake/build/bin/m78" replies "$out/$file.in" 200 > "$out/$file.out"; done
done
python3 -B "$here/compare.py" check "$out" 200
for set in known fresh unit sparse difference; do echo "times $set"; "$here/.lake/build/bin/m78" times "$out/$set.in" 200 5 | tee "$out/$set.times"; done
