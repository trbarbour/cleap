#!/usr/bin/env bash
# Step M17 (doc/TASK-LEAN-AFTER-476.md): the measurement behind doc/reports/REPORT-M17.md. Outside the build and CI.
#   scripts/m17/run.sh DIR    writes DIR/*.out, checks them and prints the counts. A few minutes on 4 cores.
# Run it after `lake build`. The systems come from fixed seeds, so all but the times is the same in each run. Every process has a limit of
# 6 GB on its address space, of which Lean's runtime reserves about 3 without using them, and one of 15 minutes; DIR/peak.log has what was in use.
# `python3 scripts/m17/kernel.py DIR` then times a sample in Lean's kernel.
set -euo pipefail
out=$1
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"; rm -f "$out"/{residual,stress,peak}.log "$out"/*.out
(cd "$here" && lake build m17)
export M17="python3 $here/../m14/peak.py 6000 900 $here/.lake/build/bin/m17"
$M17 residual "$here/../m15/residual.tsv" > "$out/residual.out" 2>> "$out/peak.log"
{ for set in A B; do for from in 0 5000 10000 15000; do echo "value $set $from $((from + 5000))"; done; done
  for from in 0 5000; do echo "value C $from $((from + 5000))"; done
  for set in A B; do for from in 0 10000; do echo "any $set $from $((from + 10000))"; done; done
  echo "any C 0 10000"
  for from in 0 2500 5000 7500; do echo "any E $from $((from + 2500))"; done
} | xargs -P 4 -L 1 sh -c '$M17 "$1" "$2" "$3" "$4" > "$0/$1.$2.$3.out" 2>> "$0/peak.log"' "$out"
for i in 197 338 341 4958; do $M17 stress E $i; done > "$out/stress.out" 2>> "$out/peak.log"
python3 "$here/summary.py" "$out"
