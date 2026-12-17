#!/usr/bin/env bash
# Y4 (doc/TASK-K2.md, part A5): what the prefix of a pruned parallel round evaluates, in compiled
# code, with the level bound once (`once`, today's `gprefix`) and named twice (`twice`, the old
# text). Each row: branching k, depth n, fork depth d; the round's logical counts; then, per
# version, probe entries (visit evaluations), store builds (checks those evaluations attempted)
# and solver calls, counted from the stderr lines of BenchY4.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build bench-y4 >/dev/null
B=.lake/build/bin/bench-y4
row() {
  local k=$1 n=$2 d=$3 b=${4:-100000} out
  printf '| %s | %s | %s | %s |' "$k" "$n" "$d" "$b"
  for v in once twice; do
    out=$("$B" "$v" "$k" "$n" "$d" "$b" 2>/tmp/bench-y4.err)
    if [ "$v" = once ]; then
      printf ' %s |' "$(echo "$out" | awk '{print $3 " / " $5}')"
    fi
    printf ' %s / %s / %s |' \
      "$(grep -c '^Y4 visit' /tmp/bench-y4.err || true)" \
      "$(grep -c '^Y4 solve' /tmp/bench-y4.err || true)" \
      "$(awk '/^Y4 visit/ {s += $3} END {print s + 0}' /tmp/bench-y4.err)"
  done
  echo
}
echo '| k | depth | fork depth | node budget | logical nodes / attempts | once: probes / solver calls / guard checks | twice: probes / solver calls / guard checks |'
echo '| --- | --- | --- | --- | --- | --- | --- |'
for d in 0 2 4 6 8 10; do row 2 4 "$d"; done
for d in 0 1 2 3 4; do row 8 2 "$d"; done
for d in 5 6; do row 2 2 "$d"; done
for b in 5 12 40; do row 8 2 2 "$b"; done
