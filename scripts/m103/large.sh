#!/usr/bin/env bash
# Step M103: `#logic_neg_show` on step M91's request `sum` with small and large inputs, with the test and with the proof, each in a new process, three times. PROTOCOL.md says what it is for.
#   scripts/m103/large.sh DIR
# It writes DIR/large.tsv. Run it after `lake build`, on a machine that does nothing else.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")"
lake build
LEAN_PATH=$(lake env printenv LEAN_PATH); export LEAN_PATH
big=1000000000000000000000000000000
for case in "2 3" "2 300" "2 3000" "2 30000" "2 $big" "300 3" "3000 3" "30000 3" "$big $big"; do
  for kind in any value; do
    for way in test proof test proof test proof; do
      printf 'import Command\nm103_large "%s" "%s" %s\n' "$way" "$kind" "$case" > "$out/One.lean"
      (ulimit -v 9000000; exec timeout 60 lean -j1 "$out/One.lean") > "$out/one.txt" 2>&1 || true
      grep -aP '^LARGE\t' "$out/one.txt" || printf 'LARGE\t%s\t%s\t%s\t%s\t-\tLean ended\n' "$way" "$kind" ${case}
    done
  done
done > "$out/large.tsv"
rm "$out/One.lean" "$out/one.txt"
