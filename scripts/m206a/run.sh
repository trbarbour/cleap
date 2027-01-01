#!/usr/bin/env bash
# Step M206A: `#logic_neg_confirm` before and now. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false scripts/m206a/run.sh DIR [stops|time]...
# Use a machine that does nothing else, with 16 GB. It takes about an hour.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
# The commands' names are made the same in the text of the requests' module and in what it says, so that only the check differs.
stops() { (cd "$here/.." && lake env lean "${options[@]}" "$out/$1/Runs.lean" | sed 's/#m203_one/#logic_neg_confirm/g' > "$out/$2"); }
[ $# -gt 0 ] || set -- stops time
for part in "$@"; do case $part in
  stops)
    (cd "$here/.." && lake build Cleap.Bridge.M116Tests Cleap.Bridge.M203Pieces > /dev/null)
    mkdir -p "$out/before" "$out/now"
    cp "$here/m139a/Runs.lean" "$out/now/Runs.lean"
    sed 's/#logic_neg_confirm/#m203_one/g; 0,/^import /s/^import /import Cleap.Bridge.M203Pieces\nimport /' "$here/m139a/Runs.lean" > "$out/before/Runs.lean"
    stops before before-1; stops now after-1; stops now after-2; stops before before-2
    for side in before-1 after-1 after-2 before-2; do
      [ "$(wc -l < "$out/$side")" = 37 ] || { echo "$side doesn't have the 37 requests" >&2; exit 1; }
    done
    python3 -B "$here/m166a/answers.py" "$out" > "$out/answers.txt" || echo "a claim about the stops fails: $out/answers.txt" >&2;;
  time)
    # In step M206's program `now` is the command before, and `mixed` the public command.
    M206_WAYS=now,again,mixed,before bash "$here/m206/run.sh" "$out" wrong:long:3 wrong:new:3 whole:long:3 whole:new:3 limits:large:1 whole:dense:2 whole:short:2;;
  *) echo "no such part: $part" >&2; exit 1;;
esac; done
