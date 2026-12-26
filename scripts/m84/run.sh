#!/usr/bin/env bash
# Step M84 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M84.md. Outside the build and CI.
#   scripts/m84/run.sh DIR
# writes the requests DIR/*.in and the runs, and prints the counts, after `lake build`. The systems come from fixed seeds, so all but the times is the same in
# each run. PROTOCOL.md says what is compared.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
mkdir -p "$here/.lake"
(cd "$here" && leanc -c count.c -o .lake/count.o && lake build m84 m84count) > "$out/build.txt" 2>&1 || { tail -30 "$out/build.txt" >&2; exit 1; }
for step in m30 m34 m84; do python3 -B "$here/../$step/cases.py" "$out"; done > "$out/cases.txt"
bin=$here/.lake/build/bin
python3 -B "$here/emitted.py" "$here/../.." > "$out/emitted.txt"
for set in old deep held; do
  for question in tree verdict search explain; do
    for way in library once; do "$bin/m84count" "$out/$set.in" $question $way > "$out/$set.$question.$way.count"; done
  done
done
# The times: nothing else runs now.
for k in 1 2 3; do
  order="library once"
  [ $((k % 2)) = 0 ] && order="once library"
  for set in old deep held; do
    for question in tree verdict search explain; do
      for way in $order; do "$bin/m84" "$out/$set.in" $question "$way" > "$out/$set.$question.$way.$k"; done
    done
  done
done
python3 -B "$here/summary.py" "$out"
