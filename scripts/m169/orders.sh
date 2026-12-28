#!/usr/bin/env bash
# Step M169: the second question of PROTOCOL.md, the order of the unknowns with and without the first one. After `run.sh DIR`, on a machine that does nothing else.
#   scripts/m169/orders.sh DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$1" && pwd)
(cd "$here" && lake build m169)
m169="$here/.lake/build/bin/m169"
each() {
  for set in fresh unit sparse difference mixed later held drawn coarse unseen; do
    for part in turns:200 seeds:200 edit:200 adds:200 grow:200 rise:200 recast:200 turns:20 seeds:20; do "$1" "$set" "${part%:*}" "${part#*:}" | sed "s/^/$set\t${part%:*}\t${part#*:}\t/"; done
  done
}
follow() { "$m169" all trace "$out/streams/$1.$2" "$3"; }
clock() { "$m169" orders "$out/streams/$1.$2" "$3" 5; }
each follow | python3 -B "$here/pack.py" | xz -9e > "$out/trace-all.tsv.xz"
each clock | xz -9 > "$out/times-orders.tsv.xz"
python3 -B "$here/orders.py" "$out"
