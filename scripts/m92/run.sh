#!/usr/bin/env bash
# Step M92 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M92.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m92/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else. It needs valgrind.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m92)
export m92=$here/.lake/build/bin/m92 out
python3 -B "$here/cases.py" "$out"
timed=(any/any+any any/128+256 256/128+256 128/128+128 256/256+256)
for set in long3 longer stretched3 joined3 joined4 huge; do
  for k in 0 1 2 3 4; do
    for i in 0 1 2 3 4; do way=${timed[$(((i + k) % 5))]}; "$m92" "$out/$set.in" "$way" > "$out/$set.${way/\//_}.$k"; done
  done
  for way in 64/64+64 128/128+256; do "$m92" "$out/$set.in" "$way" > "$out/$set.${way/\//_}.0"; done
done
for set in plain equal; do for way in "${timed[@]}" 64/64+64 128/128+256; do "$m92" "$out/$set.in" "$way" > "$out/$set.${way/\//_}.0"; done; done
for set in plain equal long3 longer stretched3 joined3 joined4 huge; do
  for way in 256/128+256 128/128+128 256/256+256 64/64+64 128/128+256; do echo "$set $way"; done
done | xargs -P4 -L1 bash -c '"$m92" "$out/$0.in" "$1" stages > "$out/$0.${1/\//_}.stages"'
one() { valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$m92" "$out/$1.in" "$2" 2>&1 > /dev/null | awk -v set="$1" -v way="$2" '/I *refs/ { gsub(",", "", $NF); print set, way, $NF }'; }
export -f one
for set in plain equal; do for way in "${timed[@]}"; do echo "$set $way"; done; done | xargs -P4 -L1 bash -c 'one $0 $1' | sort > "$out/instructions"
python3 -B "$here/summary.py" "$out"
