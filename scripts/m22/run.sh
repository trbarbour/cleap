#!/usr/bin/env bash
# Step M22 (doc/TASK-LEAN-PARALLEL-478.md): the measurement behind doc/reports/REPORT-M22.md. Outside the build and CI.
#   scripts/m22/run.sh DIR    writes DIR/*.out, checks every run against an independent one, and prints the counts. A few minutes on 4 cores.
# Run it after `lake build`. The systems come from the fixed seeds of step M14, so all but the times is the same in each run. Every process has a
# limit of 6 GB on its address space, of which Lean's runtime reserves about 3 without using them, and one of 15 minutes; DIR/peak.log has
# what was in use. If a process failed, or a system is missing, the summary says so and fails. `python3 scripts/m22/kernel.py DIR` then times a sample in Lean's kernel.
set -euo pipefail
out=$1
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"; rm -f "$out"/peak.log "$out"/*.out
(cd "$here" && lake build m22)
export M22="python3 $here/../m14/peak.py 6000 900 $here/.lake/build/bin/m22"
for i in 197 338 341; do $M22 alone E $i; done > "$out/alone.out" 2>> "$out/peak.log"
$M22 values "$here/../m15/residual.tsv" > "$out/values.out" 2>> "$out/peak.log"
{ for set in A B C; do echo "$set 0 10000"; done; for set in A B; do echo "$set 10000 20000"; done
  for from in 0 2500 5000 7500; do echo "E $from $((from + 2500))"; done
} | xargs -P 4 -L 1 sh -c '$M22 guards "$1" "$2" "$3" > "$0/guards.$1.$2.out" 2>> "$0/peak.log"' "$out"
python3 "$here/summary.py" "$out"
