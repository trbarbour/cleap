#!/usr/bin/env bash
# Step M24 (doc/TASK-LEAN-PARALLEL-501.md): the measurement behind doc/reports/REPORT-M24.md. Outside the build and CI.
#   scripts/m24/run.sh DIR    makes the new directory DIR, writes DIR/*.out, checks every run against an independent one, and prints the counts.
# Run it after `lake build`. The systems come from the fixed seed of step M14, so all but the times is the same in each run. Every process has
# a limit of 6 GB on its address space, of which Lean's runtime reserves about 3 without using them, and one of 15 minutes; DIR/peak.log has
# what was in use. If a process failed, or a system is missing, the summary says so and fails. It takes a minute or two on 4 cores.
# `python3 scripts/m24/kernel.py DIR` then times a sample in Lean's kernel.
set -euo pipefail
out=${1:?a new directory}
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$out"
(cd "$here" && lake build m24)
export M24="python3 $here/../m14/peak.py 6000 900 $here/.lake/build/bin/m24"
for i in 690 3288; do $M24 orders E $i > "$out/orders.$i.out" 2>> "$out/peak.log"; done
for from in 0 2500 5000 7500; do echo "$from $((from + 2500))"; done |
  xargs -P 4 -L 1 sh -c '$M24 guards E "$1" "$2" > "$0/guards.$1.out" 2>> "$0/peak.log"' "$out"
python3 "$here/summary.py" "$out"
