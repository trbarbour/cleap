#!/usr/bin/env bash
# Step M129: the requests with a pair and the shapes, five rounds, in one process each. PROTOCOL.md says what counts.
#   scripts/m129/run.sh DIR
# It writes DIR/requests.tsv, DIR/shapes.tsv and DIR/summary.txt. Run it after `lake build`, on a machine that does nothing else.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")"
lake build
LEAN_PATH=$(lake env printenv LEAN_PATH); export LEAN_PATH
keys=('"qa (0, 7), (0, 7)" qa.reply req07 round1'
  '"qa (2, 7), (2, 8)" qa.reply req28 round1'
  '"qa (⊥, 7), (0, 7)" qa.reply reqBot round1'
  '"qt6 (0, 7), (0, 7)" qt6.reply req6 round6'
  '"qt6 (2, 7), (2, 8)" qt6.reply (.make (.pair (.ofNat 2) (.ofNat 7)) (.pair (.ofNat 2) (.ofNat 8))) round6'
  '"qt7 (2, 7), (2, 8)" qt7.reply req7 round7'
  '"qa (0, 10^30), any" qa.replyAny (Request.any (.pair (.ofNat 0) (.ofNat (10 ^ 30)))) round1'
  '"qa (2, 10^30), any" qa.replyAny (Request.any (.pair (.ofNat 2) (.ofNat (10 ^ 30)))) round1'
  '"qa (0, 3000), any" qa.replyAny (Request.any (.pair (.ofNat 0) (.ofNat 3000))) round1'
  '"qa (0, 10^30 below), any" qa.replyAny (Request.any (.pair (.ofNat 0) (.succ (.ofNat (10 ^ 30))))) round1')
{
  printf 'import Pairs\nimport Cleap.Bridge.R1Tests\nopen Cleap.Bridge.R1Client Cleap.Bridge.R1Tests Cleap.Bridge.G4Tutorial\nopen Cleap.Bridge.NegTable (Request)\n'
  for i in 0 1 2 3 4; do for k in "${keys[@]}"; do echo "m129_request $i $k"; done; done
  for k in "${keys[@]}"; do echo "m129_proof $k"; done
} > "$out/One.lean"
lean -j1 -Dbackward.match.sparseCases=false "$out/One.lean" > "$out/one.txt" || { cat "$out/one.txt"; exit 1; }
grep -aP '^(REQUEST|PROOF)\t' "$out/one.txt" > "$out/requests.tsv"
{
  echo 'import Pairs'
  for i in 0 1 2 3 4; do for s in numbers comb twice named huge; do for n in 2 8 32 64; do echo "m129_shape $i \"$s\" $n"; done; done; done
} > "$out/One.lean"
lean -j1 -Dbackward.match.sparseCases=false "$out/One.lean" > "$out/one.txt" || { cat "$out/one.txt"; exit 1; }
grep -aP '^SHAPE\t' "$out/one.txt" > "$out/shapes.tsv"
rm "$out/One.lean" "$out/one.txt"
python3 summary.py "$out" > "$out/summary.txt"
