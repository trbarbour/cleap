#!/usr/bin/env bash
# Step M13 (doc/TASK-M13.md): the measurement behind doc/reports/REPORT-M13.md. Outside the build and CI.
#   scripts/m13/run.sh DIR [SET...]    writes DIR/SET.{gen,base,sums,values,cycle} and prints the counts (sets A B C D E)
# Run it after `lake build`. Set E takes the longest and has the largest systems. The systems
# come from fixed seeds, so all but the times is the same in each run. `python3 scripts/m13/kernel.py DIR 4` then times a sample in Lean's kernel.
set -euo pipefail
out=$1; shift
[ $# -gt 0 ] || set -- A B C D E
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
(cd "$here" && lake build m13)
for what in gen base sums values cycle; do
  pids=()
  for set in "$@"; do "$here/.lake/build/bin/m13" "$what" "$set" > "$out/$set.$what" & pids+=($!); done
  for p in "${pids[@]}"; do wait "$p"; done
done
python3 "$here/summary.py" "$out" "$@"
