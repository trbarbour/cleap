#!/usr/bin/env bash
# Step M104 (doc/TASK-LEAN-AFTER-867.md): the measurement behind doc/reports/REPORT-M104.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m104/run.sh DIR
# writes the requests DIR/*.in and the runs, fits the predictors and prints how good they are. Run it after `lake build`, on a machine that does nothing else. It needs valgrind.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m104)
m104=$here/.lake/build/bin/m104
python3 -B "$here/cases.py" "$out"
runs=(t_plain:256 t_equal:256 t_long:256 t_long:4096 t_joined:4096 plain:256 equal:256 broad:256 long:256 longer:64 longer:256 longer:4096 joined5:4096 huge:4096)
for k in 1 2 3 4 5; do for r in "${runs[@]}"; do "$m104" "$out/${r%:*}.in" "${r#*:}" none > "$out/${r/:/.}.none.$k"; done; done
for r in "${runs[@]}"; do
  for way in glance scan; do "$m104" "$out/${r%:*}.in" "${r#*:}" $way > "$out/${r/:/.}.$way"; done
  "$m104" "$out/${r%:*}.in" "${r#*:}" each > "$out/${r/:/.}.each"
done
export m104 out
one() { valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$m104" "$out/$1.in" 256 "$2" 2>&1 > /dev/null | awk -v set="$1" -v way="$2" '/I *refs/ { gsub(",", "", $NF); print set, way, $NF }'; }
export -f one
for set in plain longer; do for way in none steps entries glance scan; do echo "$set $way"; done; done | xargs -P4 -L1 bash -c 'one $0 $1' | sort > "$out/instructions"
python3 -B "$here/evaluate.py" "$out"
