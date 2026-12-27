#!/usr/bin/env bash
# Step M135 (doc/TASK-LEAN-AFTER-1033.md): the measurement behind doc/reports/REPORT-M135.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m135/run.sh DIR [SEED COUNT]
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`. The counts run side by side, the timed runs one after another.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
kinds="twos strip purse crowd circle thick digits"
settings="usual rounds=1 rounds=2 steps=10 steps=50 steps=200 facts=15 facts=30 facts=120 archive=20 archive=100 divisors=0 divisors=10 divisors=100 divisors=10000
  table=128 table=256 table=2048 sums=64 sums=256 sums=1024 final=64 final=1024 sums=1024,final=1024"
(cd "$here" && lake build m135)
python3 -B "$here/asked.py" "$out" "${2:-1350}" "${3:-300}"
export here out
one() { local limits=(); [ "$2" = usual ] || IFS=, read -ra limits <<< "$2"; "$here/.lake/build/bin/m135" finder "$out/$1.in" ${limits[@]+"${limits[@]}"} > "$out/$1.$2"; }
export -f one
for setting in $settings; do for kind in $kinds; do echo "$kind $setting"; done; done | xargs -P"$(nproc)" -L1 bash -c 'one "$@"' one
for kind in $kinds; do python3 -B "$here/tables.py" "$here/.lake/build/bin/m135" "$out/$kind.in" 10 "$(nproc)" > "$out/$kind.today"; done
# The clock, on an idle machine: compiled, and in the interpreter as a command runs it.
for kind in $kinds; do
  if [ "$kind" = twos ] || [ "$kind" = strip ]; then cp "$out/$kind.in" "$out/$kind.some"; else head -n 60 "$out/$kind.in" > "$out/$kind.some"; fi
  "$here/.lake/build/bin/m135" finder "$out/$kind.some" > "$out/$kind.compiled"
  (cd "$here" && lake env lean --run Measure.lean finder "$out/$kind.some") > "$out/$kind.interpreted"
done
# shellcheck disable=SC2086
python3 -B "$here/summary.py" "$out" $settings
