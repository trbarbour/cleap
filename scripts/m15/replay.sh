#!/usr/bin/env bash
# Step M15: a theorem in Lean's kernel for each sum of `residual.tsv` and `supplied.tsv`, one after the other, and the times.
#   scripts/m15/replay.sh DIR     DIR is that of run.sh; writes DIR/replay.tsv. About a minute.
set -euo pipefail
dir=$(cd "$1" && pwd)
cd "$(dirname "$0")"
# The control: the first certificate with one multiplier more must be refused.
sed -n '/\tsum\t/{s/]$/, 1]/p;q}' residual.tsv > "$dir/wrong.tsv"
[ -s "$dir/wrong.tsv" ]
if M15_DIR=$dir M15_FILES=$dir/wrong.tsv lake env lean -j1 Replay.lean > "$dir/wrong.log" 2>&1; then echo "a wrong certificate was accepted" >&2; exit 1; fi
grep -q "type mismatch" "$dir/wrong.log" || { cat "$dir/wrong.log" >&2; exit 1; }
M15_DIR=$dir M15_FILES=residual.tsv:supplied.tsv lake env lean -j1 Replay.lean > "$dir/replay.tsv"
expected=$(cat residual.tsv supplied.tsv | grep -c $'\tsum\t')
python3 - "$dir/replay.tsv" "$expected" <<'PY'
import statistics, sys
rows = [line.rstrip("\n").split("\t") for line in open(sys.argv[1])]
assert len(rows) == int(sys.argv[2]) and all(len(r) == 6 for r in rows), "some certificate was not replayed"
for title, xs in [("kernel, ms", [int(r[2]) / 1000 for r in rows]), ("proof, nodes", [int(r[3]) for r in rows]),
                  ("proof, nodes with sharing", [int(r[4]) for r in rows])]:
    xs.sort()
    print(f"{title}: median {statistics.median(xs):.0f}, 99th percentile {xs[len(xs) * 99 // 100]:.0f}, largest {xs[-1]:.0f}, in all {sum(xs):.0f}")
print(f"{len(rows)} theorems accepted; a wrong certificate refused")
PY
