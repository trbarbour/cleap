#!/usr/bin/env bash
# When each study job checked which directory: lines.sh DIR LOGS (step CAF20). DIR is what caf17/collect.sh made. It only reads (GET).
#   LOGS/RUN-studiesN.txt   of the log of each successful study job of a run with eight: its lines about directories
set -euo pipefail
dir=$1 logs=$2
mkdir -p "$logs"
fetch() {
  [ ! -s "$3" ] || return 0
  gh api "repos/trbarbour/cleap/actions/jobs/$1/logs" | grep -a '/group-\| sources; groups ' > "$3.part"
  mv "$3.part" "$3"
}
export -f fetch
for f in "$dir"/jobs/*.jsonl; do
  run=$(basename "$f" .jsonl)
  jq -r --arg run "$run" 'select((.name | startswith("agda (studies")) and .conclusion == "success" and .started_at >= .created_at) | "\(.id) \($run)-\(.name[6:-1])"' "$f" | sort -u -k2,2 > "$logs/.of"
  [ "$(wc -l < "$logs/.of")" != 8 ] || cat "$logs/.of"
done | while read -r id name; do echo "$id $name $logs/$name.txt"; done | xargs -P 8 -L1 bash -euo pipefail -c 'fetch "$@"' _
rm "$logs/.of"
echo "$(find "$logs" -name '*.txt' | wc -l) logs"
