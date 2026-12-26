#!/usr/bin/env bash
# Step M83: machine instructions of whole processes under valgrind, where times are too noisy to decide. Needs what run.sh left in DIR. PROTOCOL.md, "After the first run".
#   scripts/m83/count.sh DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$1" && pwd)
export m83=$here/.lake/build/bin/m83 out
mkdir -p "$out/count"
for set in open m33 m45 parts scaled tens thousands; do awk 'NR % 10 == 1' "$out/$set.in"; done > "$out/count/small.in"
for set in long stretched long2 stretched2 joined; do awk 'NR % 3 == 1' "$out/$set.in"; done > "$out/count/long.in"
one() { valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$m83" "$out/count/$1.in" "$2" 2>&1 > /dev/null | awk -v set="$1" -v way="$2" '/I *refs/ { print set, way, $NF }'; }
export -f one
for set in small long; do for way in m63 any+any 64+64 64+128 128+128; do echo "$set $way"; done; done | xargs -P4 -L1 bash -c 'one $0 $1' | sort
