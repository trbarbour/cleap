#!/usr/bin/env bash
# Y3 cost measurement (doc/TASK-3y.md): elaboration time of one logic definition with N visible
# logic definitions, with every visible definition stubbed (the default) and with only the
# mentioned ones (`cleap.stubOnlyMentioned`). Usage: scripts/stub-cost.sh [N ...]
# (default 10 100 1000). Needs `lake build Cleap` first. Writes nothing into the repository.
set -euo pipefail
cd "$(dirname "$0")/.."
sizes=("$@")
[ "${#sizes[@]}" -gt 0 ] || sizes=(10 100 1000)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for n in "${sizes[@]}"; do
  for mode in false true; do
    f="$tmp/Cost_${n}_${mode}.lean"
    {
      echo "import Cleap"
      echo "open Lean Elab Command in"
      echo "elab \"#timed \" c:command : command => do"
      echo "  let t0 ← IO.monoNanosNow"
      echo "  elabCommand c"
      echo "  let t1 ← IO.monoNanosNow"
      echo "  logInfo m!\"timed: {(t1 - t0) / 1000} us\""
      echo "inductive N where"
      echo "  | zero"
      echo "  | succ (n : N)"
      echo "  deriving Lifted"
      echo "set_option cleap.stubOnlyMentioned $mode"
      echo "@[logic] def d0 : N := .zero"
      for ((i = 1; i < n; i++)); do
        echo "@[logic] def d$i : N := .succ d$((i - 1))"
      done
      for ((j = 0; j < 5; j++)); do
        echo "#timed @[logic] def m$j (x : N) : N := .succ d$((n - 1))"
      done
    } > "$f"
    start=$(date +%s.%N)
    out=$(lake env lean "$f" 2>&1)
    end=$(date +%s.%N)
    us=$(echo "$out" | sed -n 's/.*timed: \([0-9]*\) us.*/\1/p' | sort -n | head -n 3 | tail -n 1)
    total=$(echo "$end - $start" | bc)
    echo "N=$n stubOnlyMentioned=$mode: one definition (median of 5) ${us} us; whole file ${total} s"
  done
done
