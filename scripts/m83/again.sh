#!/usr/bin/env bash
# Step M83: the second look that PROTOCOL.md describes under "After the first run". Needs what run.sh left in DIR.
#   scripts/m83/again.sh DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$1" && pwd)
m83=$here/.lake/build/bin/m83
sets="m33 m45 parts scaled tens thousands long stretched long2 stretched2 joined"
mkdir -p "$out/again"
ways=(any+any 64+64 64+128 128+128)
for k in 0 1 2 3 4 5 6; do
  for i in 0 1 2 3; do
    way=${ways[(k + i) % 4]}
    for set in $sets; do "$m83" "$out/$set.in" "$way" > "$out/again/$set.$way.$k"; done
  done
done
for set in $sets; do "$m83" "$out/$set.in" 128+256 > "$out/again/$set.128+256.0"; done
python3 -B "$here/again.py" "$out"
