#!/usr/bin/env bash
# Step M85 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M85.md. Outside the build and CI. Needs valgrind and Python 3.12.
#   scripts/m85/run.sh DIR
# writes the requests DIR/*.in and the runs, and prints the comparisons, after `lake build`. The systems come from fixed seeds, so all but the times is the same in
# each run. PROTOCOL.md says what is compared. About 5 minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build) > "$out/build.txt" 2>&1 || { tail -30 "$out/build.txt" >&2; exit 1; }
python3 -B "$here/cases.py" "$out"
bin=$here/.lake/build/bin/m85
# RUN SET WAY LIMITS: the calls in the compiled program, from outside, with a new file at each call of `mark`.
count() {
  local run=$1 set=$2 way=$3
  shift 3
  rm -rf "$out/$run.$way.calls" && mkdir "$out/$run.$way.calls"
  valgrind --tool=callgrind --callgrind-out-file="$out/$run.$way.calls/calls" --dump-before='*M85Measure_mark*' \
    "$bin" "$out/$set.in" "$way" "$@" > "$out/$run.$way" 2> "$out/$run.$way.err"
}
model() { local run=$1 set=$2; shift 2; "$bin" "$out/$set.in" model "$@" > "$out/$run.model"; }
all=1000000
model plain small 60 $all
for way in m63 m75 m51; do count plain small $way 60 $all & done
wait
model tens tens 60 20;                    count tens tens m63 60 20 &
model few small 6 500;                    count few small m63 6 500 &
model round small 60 500 1 2000 1000;     count round small m63 60 500 1 2000 1000 &
wait
model steps small 60 500 8 6 1000;        count steps small m63 60 500 8 6 1000 &
model archive small 60 500 8 2000 3;      count archive small m63 60 500 8 2000 3 &
wait
python3 -B "$here/counts.py" "$out" plain tens few round steps archive
# The times: nothing else runs now.
model held held 60 $all
for k in 1 2 3 4 5; do
  order=(m63 m75 m51)
  [ $((k % 2)) = 0 ] && order=(m51 m75 m63)
  for way in "${order[@]}"; do "$bin" "$out/held.in" "$way" 60 $all > "$out/held.$way.$k"; done
done
python3 -B "$here/times.py" "$out"
