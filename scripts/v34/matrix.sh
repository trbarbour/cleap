#!/usr/bin/env bash
# Step V34, item 4: the whole matrix, made again. Run it from the repository's root after `lake build`:
#   scripts/v34/matrix.sh            compares with scripts/v34/baseline.tsv, and fails on a difference
#   scripts/v34/matrix.sh FILE       writes it to FILE
# A line is a setting, a unit, a column and the answer. The plain answers are written in full, and for each setting only
# those that differ from the plain ones in the same module: a message has names in it, and which part of a name Lean
# prints depends on the module. The file is a record of fc304421: where the checks have changed since, a difference is what
# the comparison is for, and no failure of this step's.
set -euo pipefail
here=$(dirname "$0")
raw=$(mktemp)
trap 'rm -f "$raw" "$raw.out"' EXIT
export V34_OUT=$raw
for m in Scope Unfolding Limits; do lake env lean "Cleap/Tests/V34$m.lean"; done
"$here/orders.sh" > /dev/null
python3 -I "$here/matrix.py" "$raw" > "$raw.out"
if [ $# -gt 0 ]; then cp "$raw.out" "$1"; else diff "$here/baseline.tsv" "$raw.out" && echo "the matrix is the recorded one"; fi
