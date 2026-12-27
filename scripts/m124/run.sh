#!/usr/bin/env bash
# Step M124 (doc/TASK-LEAN-AFTER-976.md): the measurement behind doc/reports/REPORT-M124.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m124/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`. The counts run side by side, the timed runs one after another.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m124)
python3 -B "$here/held.py" "$out"
old="old-small old-modest old-factor old-large old-mixed"
new="small modest factor large mixed plain"
export here out
one() { "$here/.lake/build/bin/m124" "$out/$1.in" "$2" "$3" scan divided shared quarter half extra scan2 divided2 > "$out/$1.$2.$3"; }
export -f one
for set in $old $new; do for budget in "1000 10" "1000 100" "1000 1000" "12 1000"; do echo "$set $budget"; done; done | xargs -P"$(nproc)" -L1 bash -c 'one "$@"' one
echo "=== old requests"; python3 -B "$here/summary.py" "$out" $old
echo "=== new requests"; python3 -B "$here/summary.py" "$out" $new
echo "=== the lost points, 1000 steps and 1000 divisors"; python3 -B "$here/lost.py" "$out" $old -- $new
for k in 1 2 3; do for set in $new; do
  "$here/.lake/build/bin/m124" "$out/$set.in" 1000 1000 scan divided shared quarter half extra | cut -f1,2,8 > "$out/$set.time.$k"
done; done
echo "=== time"; python3 -B "$here/times.py" "$out" $new
