#!/usr/bin/env bash
# What one line of progress costs: 20 s of a line every 0.2 s over 1,500 finished modules, more than the three parts make (step CAF25).
set -euo pipefail
tmp=$(mktemp -d)
. "$(dirname "$0")/tell.sh"
trap 'kill "$teller" 2>/dev/null || :; rm -rf "$tmp"' EXIT
for d in a b c d e; do mkdir "$tmp/$d"; (cd "$tmp/$d"; printf '%s\0' M{1..300}.agdai M{1..300}.agda | xargs -0 touch); done
exec {alive}> >(tell $$ 0.2 2> "$tmp/log"); teller=$!
sleep 20
read -ra t < <(sed 's/.*) //' "/proc/$teller/stat")
lines=$(wc -l < "$tmp/log")
echo "$lines lines with $(find /proc -maxdepth 1 -name '[0-9]*' | wc -l) processes on the machine: $(((t[11] + t[12] + t[13] + t[14]) * 10 / lines)) ms of processor time each"
