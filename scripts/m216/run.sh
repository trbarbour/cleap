#!/usr/bin/env bash
# Step M216: where an editor's time goes. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false scripts/m216/run.sh DIR [parts|editor]...
# 16 GB, and a machine that does nothing else.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M203Pieces KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long > /dev/null
{ sed '$d' "$here/m176/Runs.lean" | sed 's/^import Measure$/&\nimport Cleap.Bridge.M203Pieces\nimport Lean.Server.References/'; sed '$d' "$here/m195/Split.lean" | sed '$d'; cat "$here/m216/Parts.lean"; } > "$out/Parts.lean"
python3 -B "$here/m176/requests.py" held "$out/held.in"
python3 -B "$here/m203/requests.py" large "$out/large.in"
python3 -B "$here/m216/requests.py" "$out/dense.in"
{ grep -P '^(bakery-100|exams-10)\t' "$out/held.in"; grep -P '^exams-13\t' "$out/large.in"; cat "$out/dense.in"; } > "$out/all.in"
export M176_MODE=none M195_FILE="$out/all.in"
M216_MODE=text M216_OUT="$out/all.text" lake env lean "${options[@]}" "$out/Parts.lean"
[ $# -gt 0 ] || set -- parts editor
for part in "$@"; do case $part in
  parts) M216_MODE=parts M216_RUNS=5 M216_OUT="$out/parts.part" lake env lean "${options[@]}" "$out/Parts.lean"; mv "$out/parts.part" "$out/parts.txt";;
  editor) python3 -B "$here/m216/editor.py" "$out/Parts.lean" "$out/all.in" "$out/editor.json" $(cut -f1 "$out/all.in") | cut -c1-200;;
  *) echo "no such part: $part" >&2; exit 1;;
esac; done
