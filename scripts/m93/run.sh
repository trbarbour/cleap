#!/usr/bin/env bash
# Step M93 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M93.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m93/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else. It needs valgrind.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m93)
export m93=$here/.lake/build/bin/m93 out
python3 -B "$here/cases.py" "$out"
ways=(m83 plain refusals sums plain+leave sums+leave stop)
sets=(plain equal middle long4 stretched4 joined5)
for limits in 64+64 64+128; do
  for set in "${sets[@]}"; do
    for k in 0 1 2 3 4; do
      for i in 0 1 2 3 4 5 6; do way=${ways[$(((i + k) % 7))]}; "$m93" "$out/$set.in" $limits "$way" > "$out/$set.$limits.$way.$k"; done
    done
    "$m93" "$out/$set.in" $limits repeats > "$out/$set.$limits.repeats"
    for way in refusals sums plain+leave sums+leave; do "$m93" "$out/$set.in" $limits "$way" count > "$out/$set.$limits.$way.count"; done
  done
done
one() { valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$m93" "$out/$1.in" "$2" "$3" 2>&1 > /dev/null | awk -v a="$1 $2 $3" '/I *refs/ { gsub(",", "", $NF); print a, $NF }'; }
export -f one
for limits in 64+64 64+128; do for set in "${sets[@]}"; do for way in "${ways[@]}"; do echo "$set $limits $way"; done; done; done | xargs -P4 -L1 bash -c 'one $0 $1 $2' | sort > "$out/instructions"
python3 -B "$here/summary.py" "$out"
