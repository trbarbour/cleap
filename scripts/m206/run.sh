#!/usr/bin/env bash
# Step M206: the public command and `#m206_lazy`. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false [M206_WAYS=now,again,mixed,before] scripts/m206/run.sh DIR [RUN...]
# RUN is a mode, a set and a number of rounds, such as whole:long:4. Without one, all of the protocol's.
# Use a machine that does nothing else, with 16 GB. It takes about an hour.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M203Pieces KicsLean/Cleap.Bridge.M206Confirm KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long > /dev/null
{ sed '$d' "$here/m176/Runs.lean" | sed 's/^import Measure$/&\nimport Cleap.Bridge.M203Pieces\nimport Cleap.Bridge.M206Confirm/'; sed '$d' "$here/m195/Split.lean" | sed '$d'; sed '$d' "$here/m203/Pieces.lean" | sed '$d'; cat "$here/m206/Lazy.lean"; } > "$out/Runs.lean"
# The requests as step M203A's run.sh makes them.
if [ ! -f "$out/short.in" ]; then
  python3 -B "$here/m176/requests.py" held "$out/held.in"
  for set in first held again; do python3 -B "$here/m159/made.py" $set "$out/m159-$set.in"; done
  { grep -hE '^(bakery-(28|45|70|91)|exams-(5|7|9))'$'\t' "$out"/m159-*.in; grep -E '^(bakery-100|exams-10|dense-28-8|dense-56-40|dense-90-95|fill-26-25)'$'\t' "$out/held.in"; } > "$out/long.in"
  { python3 -B "$here/m203/requests.py" new "$out/made.in"; cat "$out/made.in"; grep -hE '^exams-(6|8)'$'\t' "$out"/m159-*.in; } > "$out/new.in"
  python3 -B "$here/m203/requests.py" large "$out/large.in"
  grep -hE '^(dense|fill)-' "$out"/m159-*.in > "$out/dense.in"
  python3 -B "$here/m141/short.py" "$out/every.in"
  awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
fi
[ $# -gt 0 ] || set -- whole:long:4 whole:new:4 whole:dense:3 whole:short:3 wrong:long:3 wrong:new:3 limits:large:1 parts:long:1 parts:new:1 depth:long:1 depth:new:1
for run in "$@"; do
  IFS=: read -r mode set rounds <<< "$run"
  M206_MODE=$mode M206_FILE="$out/$set.in" M206_OUT="$out/$mode-$set.part" M206_RUNS=$rounds lake env lean "${options[@]}" "$out/Runs.lean"
  mv "$out/$mode-$set.part" "$out/$mode-$set.txt"
done
