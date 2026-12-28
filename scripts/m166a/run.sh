#!/usr/bin/env bash
# Step M166A: `#logic_neg_confirm` before and after its check leaves out the zeros of the rows. Outside the build and CI. PROTOCOL.md says what is claimed.
#   [ONLY=stop] scripts/m166a/run.sh BEFORE DIR
# BEFORE is a checkout with the command as it was (main d131e82a). Use a machine that does nothing else, with 16 GB. ONLY keeps the requests of the first part whose tag starts so, and leaves out the second part.
set -euo pipefail
here=$(cd "$(dirname "$0")/../.." && pwd)
before=$(cd "$1" && pwd)
out=$(mkdir -p "$2" && cd "$2" && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
for tree in "$before" "$here"; do (cd "$tree" && lake build Cleap.Bridge.M116Tests > /dev/null); done
# From DIR, so that the file has the same module name in both, and so the constants have the same names.
cp "$here/scripts/m139a/Runs.lean" "$out/Runs.lean"
turn() { (cd "$1" && lake env lean "${options[@]}" "$out/Runs.lean" > "$out/$2"); }
turn "$before" before-1
turn "$here" after-1
turn "$here" after-2
turn "$before" before-2
failed=0
python3 -B "$here/scripts/m166a/answers.py" "$out" | tee "$out/answers.txt" || failed=1
if [ -n "${ONLY:-}" ]; then exit "$failed"; fi
cd "$here/scripts/m121"
lake build m121 KicsLean/Cleap.Bridge.M166Guards KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long > /dev/null
for set in first held again; do python3 -B "$here/scripts/m159/made.py" $set "$out/$set.in"; done
grep -hE '^(bakery-(28|45|70|91)|exams-(5|7|9)|(dense|fill)-[^'$'\t'']*)'$'\t' "$out"/{first,held,again}.in > "$out/long.in"
python3 -B "$here/scripts/m141/short.py" "$out/every.in"
awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
timed() { M166_MODE=public M166_FILE="$out/$1.in" M166_OUT="$out/$1.txt" M166_RUNS=$2 lake env lean "${options[@]}" "$here/scripts/m166/Runs.lean"; }
timed long 5
timed short 3
python3 -B "$here/scripts/m166a/summary.py" --pack "$out" > "$here/scripts/m166a/recorded.txt"
exit "$failed"
