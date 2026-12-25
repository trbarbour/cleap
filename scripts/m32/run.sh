#!/usr/bin/env bash
# Step M32 (doc/TASK-LEAN-AFTER-562.md): the measurement behind doc/reports/REPORT-M32.md. Outside the build and CI.
#   scripts/m32/run.sh DIR    writes DIR/*.out and prints the counts. About two minutes, after `lake build`.
# The systems, the search and the recorded derivations are those of steps M23 and M28. Their `main` is cut off, since a program has only one.
# All but the times is the same in each run. The program stops with an error where the period of `grow` isn't the least one, or where a cache
# excludes less than the search alone.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd)
cd "$here"
sed '/^def main/,$d' ../m23/Measure.lean > Search.lean
sed 's/^import Measure$/import Search/' ../m28/Recorded.lean > Recorded.lean
lake build
.lake/build/bin/m32 periods > "$out/periods.out"
.lake/build/bin/m32 parts ../m23/derivations.tsv > "$out/parts.out"
.lake/build/bin/m32 loads ../m23/derivations.tsv > "$out/loads.out"
M32_OUT="$out" lake env lean -j1 Kernel.lean
cat "$out/loads.out" "$out/periods.out"
python3 summary.py "$out"
