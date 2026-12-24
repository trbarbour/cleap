#!/usr/bin/env bash
# Step CA13F: which existing checks notice a fault in the shared reader.
#
#     agda/ca13f/survey.sh <fault> <file>
#
# Puts faults/<fault>.patch into a copy of agda/ (`none`: no fault) and asks of every module under src, and every
# client and refusal of the study except this step's own, what scripts/check.sh asks: is it accepted, or refused with
# its own error and reason? It doesn't stop at the first that isn't, as check.sh does. <file> gets one line for each
# file whose verdict is no longer the right one, with the place and the text of the error; the last line counts them.
# Nothing is written into the checkout. About 25 minutes on one processor.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
[ $# = 2 ] || { echo "usage: survey.sh <fault> <file>" >&2; exit 2; }
report=$(realpath "$2")       # before any change of directory
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca13f/survey.sh" "$1" "$report")"
fi
[ "$1" = none ] || [ -f "$here/ca13f/faults/$1.patch" ] || { echo "no fault '$1'" >&2; exit 2; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r "$here/src" "$here/clients" "$here/test" "$here/cleap-agda.agda-lib" "$tmp/"
rm -rf "$tmp/clients/CA13F" "$tmp/test/refused/CA13F"
cd "$tmp"
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
[ "$1" = none ] || patch -s -p1 < "$here/ca13f/faults/$1.patch"

total=0 wrong=0
report() { # <file> <what> <Agda's output>
  wrong=$((wrong + 1))
  printf '%s: %s: %s\n' "$1" "$2" "$(grep -v '^ *Checking ' <<<"$3" | head -3 | tr '\n' ' ' | sed "s|$tmp/||g" | cut -c1-260)"
}
{
  echo "# fault $1"
  while IFS= read -r f; do
    total=$((total + 1))
    case $f in
      test/refused/*)
        want=$(sed -n 's/^-- expect: \([A-Za-z.]*\)$/\1/p' "$f"); why=$(sed -n 's/^-- because: //p' "$f")
        if out=$(agda "$f" 2>&1); then report "$f" "accepted" ""
        elif ! grep -qF "[$want]" <<<"$out" || ! grep -qF -- "$why" <<<"$out"; then report "$f" "refused for another reason" "$out"; fi ;;
      *) out=$(agda "$f" 2>&1) || report "$f" "refused" "$out" ;;
    esac
  done < <(find src clients test/refused -name '*.agda' ! -path 'clients/main/*' | LC_ALL=C sort -t/ -k1,1r -k2)
  echo "# $total files, $wrong with another verdict"
} > "$report"
