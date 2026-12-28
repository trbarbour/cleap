#!/usr/bin/env bash
# Step M165 (doc/TASK-LEAN-AFTER-1258.md): the runs behind doc/reports/REPORT-M165.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   LAKE_ARTIFACT_CACHE=false scripts/m165/run.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about two hours.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../m121"
lake build m121 KicsLean/Cleap.Bridge.M165Limits KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long KicsLean/Cleap.Bridge.M98Client > /dev/null
for set in first held again; do python3 -B "$here/../m159/made.py" $set "$out/$set.in"; done
for set in large new; do python3 -B "$here/more.py" $set "$out/$set.in"; done
cat "$out"/{first,held,again}.in > "$out/m159.in"
python3 -B "$here/../m141/short.py" "$out/every.in"
awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
named() { grep -hE "^($1)"$'\t' "$out/m159.in" "$out/new.in"; }
pick() { grep -E "^($1)"$'\t' "$out/m159.in"; }
{ pick 'bakery-(45|50|56|63|70|77|84|91)|exams-(7|8|9)|dense-(48-100|80-35|80-100|72-90)'; cat "$out/new.in"; } > "$out/times.in"
{ pick 'bakery-28|exams-5|dense-16-100|dense-24-35|fill-32-15'; awk 'NR % 40 == 0' "$out/short.in"; } > "$out/near.in"
pick 'bakery-(10|45|50)|exams-(6|7)|dense-(48-100|80-35|72-90|40-90|32-5)' > "$out/needs.in"
pick 'bakery-45|exams-6|dense-24-100' > "$out/forms.in"
turn() { M165_MODE=$1 M165_FILE="$out/$2.in" M165_OUT="$out/$2.txt" M165_RUNS=5 lake env lean "${options[@]}" "$here/Runs.lean"; }
turn times times
turn times short
# The rest measures no time, so three of these share the machine.
turn near near & a=$!
turn needs needs & b=$!
{ turn forms forms; M165_MODE=counted M165_OUT="$out/counted.txt" lake env lean "${options[@]}" "$here/Runs.lean"; } & c=$!
wait "$a"; wait "$b"; wait "$c"
turn spent large
# Added after the counted run (PROTOCOL.md, "Repeated").
named 'bakery-50|exams-9|dense-56-50' > "$out/again.in"
named 'bakery-(70|77|84)|exams-(8|9)|dense-(72-90|76-100|80-100)' > "$out/wrong-first.in"
named 'bakery-77|dense-(56-50|76-100|80-35)' > "$out/wrong-last.in"
M165_MODE=times M165_FILE="$out/again.in" M165_OUT="$out/again.txt" M165_RUNS=10 lake env lean "${options[@]}" "$here/Runs.lean"
turn wrong-first wrong-first
turn wrong-last wrong-last
named 'bakery-(45|70|84)|exams-(7|8|9)' > "$out/first.in"
turn check-first first
cat "$out"/wrong-{first,last}.txt > "$out/wrong.txt"
python3 -B "$here/summary.py" --pack "$out" > "$here/recorded.txt"
