#!/usr/bin/env bash
# Step M21: a theorem in Lean's kernel for each result of a run, one after the other, and the times.
#   scripts/m21/replay.sh DIR     DIR is that of run.sh; writes DIR/replay.tsv. Less than a minute.
set -euo pipefail
dir=$(cd "$1" && pwd)
cd "$(dirname "$0")"
# The control: the first result with one more for the number that is asked for must be refused.
python3 - "$dir" <<'PY'
import ast, sys
from pathlib import Path
where = Path(sys.argv[1])
f = next(f for f in (line.split("\t") for line in (where / "seek").open()) if f[4] == "found")
xs = ast.literal_eval(f[6])
f[6] = str([xs[0] + 1, *xs[1:]])
(where / "wrong").write_text("\t".join(f))
PY
if M21_FILE=$dir/wrong lake env lean -j1 Replay.lean > "$dir/wrong.log" 2>&1; then echo "wrong numbers were accepted" >&2; exit 1; fi
grep -q "mismatch" "$dir/wrong.log" || { cat "$dir/wrong.log" >&2; exit 1; }
M21_FILE=$dir/seek lake env lean -j1 Replay.lean > "$dir/replay.tsv"
python3 - "$dir" <<'PY'
import statistics, sys
from pathlib import Path
where = Path(sys.argv[1])
rows = [line.rstrip("\n").split("\t") for line in (where / "replay.tsv").open()]
assert len(rows) == sum(line.split("\t")[4] == "found" for line in (where / "seek").open()), "some result was not replayed"
searched = [r for r in rows if r[6] != "-"]
for title, xs in [("check of the numbers, ms", [int(r[2]) / 1000 for r in rows]), ("proof, nodes", [int(r[3]) for r in rows]),
                  ("proof, nodes with sharing", [int(r[4]) for r in rows]), ("the search in the kernel, ms", [int(r[6]) / 1000 for r in searched]),
                  ("the search, ms for a unit", [int(r[6]) / 1000 / int(r[5]) for r in searched])]:
    xs.sort()
    print(f"{title}: median {statistics.median(xs):.1f}, largest {xs[-1]:.1f}, in all {sum(xs):.0f} ({len(xs)})")
print(f"{len(rows)} theorems accepted; wrong numbers refused")
PY
