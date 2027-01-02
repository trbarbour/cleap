#!/usr/bin/env bash
# Step M224: the stages of a refusal. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false scripts/m224/run.sh DIR [same|stops|exams|right|days|long|adopted|held|editor|pieces]...
# 16 GB, and a machine that does nothing else, for about two hours. Each part adds to its own file, so a part is run into a new folder or not at all.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M224Reason KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long KicsLean/Cleap.Bridge.M116Tests > /dev/null
{ sed '$d' "$here/m176/Runs.lean" | sed 's/^import Measure$/&\nimport Cleap.Bridge.M224Reason/'; cat "$here/m224/Stages.lean"; } > "$out/Stages.lean"
python3 -B "$here/m176/requests.py" held "$out/held.in"
python3 -B "$here/m203/requests.py" large "$out/large.in"
cat "$out/held.in" "$out/large.in" > "$out/all.in"
export M176_MODE=none M224_FILE="$out/all.in"
lean() { lake env lean "${options[@]}" "$out/Stages.lean"; }
ways=(now again quick)
# turns FILE FIRST LAST COMMAND...: the command for each way in each round, each time in a new process. The order turns, and is reversed in odd rounds.
turns() {
  local file=$1 first=$2 last=$3 round i at way; shift 3
  [ ! -e "$file" ] || { echo "$file is there already" >&2; exit 1; }
  for ((round = first; round <= last; round++)); do for i in 0 1 2; do
    at=$(( round % 2 == 0 ? i : 2 - i )); way=${ways[$(( (at + round / 2) % 3 ))]}
    "$@" "$way" "$round" | sed "s/^/$way\t$round\t/" >> "$file"
  done; done
}
stages() { local names=$1 layouts=$2; rm -f "$out/one"; M224_NAMES=$names M224_LAYOUTS=$layouts M224_MODE=$3 M224_ROUND=$4 M224_OUT="$out/one" lean >&2; cat "$out/one"; }
# One of the two layouts for 300 days, in turns.
days() { stages bakery-300 "$([ $(( $2 / 2 % 2 )) = 0 ] && echo one || echo lines)" "$1" "$2"; }
editor() { python3 -B "$here/m224/editor.py" "$out/Stages.lean" "$out/all.in" "$out/text" "$@"; }
# The requests of step M139A, where the kernel stops at a limit, by the command before and now.
stops() { (cd "$here/.." && lake env lean "${options[@]}" "$out/$1/Runs.lean" | sed 's/#m224_before/#logic_neg_confirm/g' > "$out/$2"); }
[ $# -gt 0 ] || set -- same stops exams days held editor pieces
for part in "$@"; do case $part in
  same) rm -f "$out/same.txt"; M224_MODE=same M224_LAYOUTS=one M224_NAMES="exams-10 bakery-100 dense-56-40 fill-60-14 bakery-300" M224_OUT="$out/same.txt" lean;;
  stops)
    mkdir -p "$out/before" "$out/now"
    cp "$here/m139a/Runs.lean" "$out/now/Runs.lean"
    sed 's/#logic_neg_confirm/#m224_before/g; 0,/^import /s/^import /import Cleap.Bridge.M224Reason\nimport /' "$here/m139a/Runs.lean" > "$out/before/Runs.lean"
    stops before before-1; stops now after-1; stops now after-2; stops before before-2
    python3 -B "$here/m166a/answers.py" "$out" > "$out/answers.txt" || echo "a claim about the stops fails: $out/answers.txt" >&2;;
  exams) turns "$out/exams.txt" 0 8 stages exams-10 "one lines";;
  days) turns "$out/days.txt" 0 7 days;;
  # Added after the counted rounds, for the cases that they left open.
  right) export M224_FAULTS=right; turns "$out/right.txt" 1 16 stages exams-10 one; unset M224_FAULTS;;
  long) export M224_FAULTS="right first"; turns "$out/long.txt" 1 12 stages bakery-300 one; unset M224_FAULTS;;
  # Step M224A, m224a/PROTOCOL.md: requests that step M224 didn't time.
  adopted) turns "$out/adopted.txt" 0 4 stages "bakery-24 bakery-160 exams-11 dense-9-8 dense-28-40 dense-56-95 fill-26-25" lines;;
  held) turns "$out/held.txt" 0 4 stages "bakery-100 exams-12 dense-56-40 dense-90-95 fill-60-14" one;;
  editor)
    rm -f "$out/text"; M224_MODE=text M224_NAMES=exams-10 M224_OUT="$out/text" lean
    turns "$out/editor.txt" 0 6 editor exams-10;;
  pieces) for i in 1 2 3; do M224_MODE=pieces M224_LAYOUTS=one M224_NAMES="exams-10" M224_OUT="$out/pieces.txt" lean; done;;
  *) echo "no such part: $part" >&2; exit 1;;
esac; done
