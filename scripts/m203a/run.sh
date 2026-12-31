#!/usr/bin/env bash
# Step M203A: `#logic_neg_confirm` before and now. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false [M203A_PART=stops] scripts/m203a/run.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about an hour.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
# The commands' names are made the same in the text of the requests' module and in what it says, so that only the check differs.
(cd "$here/.." && lake build Cleap.Bridge.M116Tests Cleap.Bridge.M159Confirm > /dev/null)
mkdir -p "$out/before" "$out/now"
cp "$here/m139a/Runs.lean" "$out/now/Runs.lean"
sed 's/#logic_neg_confirm/#m203_before/g; 0,/^import /s/^import /import Cleap.Bridge.M159Confirm\nimport /' "$here/m139a/Runs.lean" > "$out/before/Runs.lean"
stops() { (cd "$here/.." && lake env lean "${options[@]}" "$out/$1/Runs.lean" | sed 's/#m203_before/#logic_neg_confirm/g' > "$out/$2"); }
stops before before-1
stops now after-1
stops now after-2
stops before before-2
for side in before-1 after-1 after-2 before-2; do
  [ "$(wc -l < "$out/$side")" = 37 ] || { echo "$side doesn't have the 37 requests" >&2; exit 1; }
done
python3 -B "$here/m166a/answers.py" "$out" > "$out/answers.txt" || echo "a claim about the stops fails: $out/answers.txt" >&2
if [ "${M203A_PART:-}" = stops ]; then exit; fi
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M203Pieces KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M159Confirm KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long KicsLean/Cleap.Bridge.M116Tests > /dev/null
{ sed '$d' "$here/m176/Runs.lean" | sed 's/^import Measure$/&\nimport Cleap.Bridge.M203Pieces/'; sed '$d' "$here/m195/Split.lean" | sed '$d'; cat "$here/m203/Pieces.lean"; } > "$out/Runs.lean"
# The requests of step M203, made as its run.sh makes them, and step M159's dense ones.
python3 -B "$here/m176/requests.py" held "$out/held.in"
for set in first held again; do python3 -B "$here/m159/made.py" $set "$out/m159-$set.in"; done
{ grep -hE '^(bakery-(28|45|70|91)|exams-(5|7|9))'$'\t' "$out"/m159-*.in; grep -E '^(bakery-100|exams-10|dense-28-8|dense-56-40|dense-90-95|fill-26-25)'$'\t' "$out/held.in"; } > "$out/long.in"
{ python3 -B "$here/m203/requests.py" new "$out/made.in"; cat "$out/made.in"; grep -hE '^exams-(6|8)'$'\t' "$out"/m159-*.in; } > "$out/new.in"
python3 -B "$here/m203/requests.py" large "$out/large.in"
grep -hE '^(dense|fill)-' "$out"/m159-*.in > "$out/dense.in"
python3 -B "$here/m141/short.py" "$out/every.in"
awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
turn() { M203_WAYS=today,again,now M203_MODE=$1 M203_FILE="$out/$2.in" M203_OUT="$out/$1-$2.txt" M203_RUNS=$3 lake env lean "${options[@]}" "$out/Runs.lean"; }
turn whole long 4
turn whole new 4
turn whole dense 3
turn parts dense 1
turn whole short 3
turn wrong long 2
turn wrong new 2
turn limits large 1
python3 -B "$here/m203a/tables.py" --pack "$out" > "$here/m203a/recorded.txt"
