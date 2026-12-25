#!/usr/bin/env bash
# Step CA12H (doc/reports/REPORT-CA12H.md): what the safe modules can't check of themselves. The pilot's check and CI
# don't run it. With Nix installed, from anywhere:
#
#     agda/ca12h/replay.sh            all of the following; about three minutes on four cores
#     agda/ca12h/replay.sh apart      the expectations import the source language alone, and the lines that they were
#                                     written from still read so
#     agda/ca12h/replay.sh faults     four faults, each put into a copy of the real generator or reader
#
# It works on copies and leaves nothing in the checkout.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
fail() { echo "ca12h: $*" >&2; exit 1; }
case ${1:-all} in apart|faults|all) part=${1:-all} ;; *) sed -n '4,10s/^# \{0,1\}//p' "${BASH_SOURCE[0]}" >&2; exit 2 ;; esac
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  command -v nix-shell >/dev/null || fail "needs Nix (https://nixos.org/download)"
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca12h/replay.sh" "$part")"
fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
copy() { mkdir "$1"; cp -r "$here/src" "$here/clients" "$here/cleap-agda.agda-lib" "$1/"; }

# Agda itself says what CA12H.Expected imports, however far away.
apart() {
  local line others
  copy "$tmp/apart"; cd "$tmp/apart"
  agda --dependency-graph=graph.dot clients/CA12H/Expected.agda > log || { cat log >&2; fail "the expectations are not accepted"; }
  sed -n 's/^ *m[0-9]*\[label="\([^"]*\)".*/\1/p' graph.dot > imports
  grep -qx 'CA12H\.Expected' imports || fail "no imports were listed"
  others=$(grep -vxE 'CA12H\.Expected|Meaning\.Demand|Kics\.(Base|Bag)|Agda\.Primitive|Agda\.Builtin\.(Bool|Equality|List|Maybe|Nat|Sigma|Unit)' imports || true)
  [ -z "$others" ] || fail "the expectations reach more than the source language: $others"
  # The text, which no program inside Agda can see. Spaces that align columns don't count.
  while IFS= read -r line; do
    tr -s ' ' < src/Kics/Examples.agda | grep -qxF -- "$line" || fail "Kics/Examples.agda no longer has the line: $line"
  done <<'TEXT'
coin = 0 ⁇ 1
sharedCoin = bind x ⇐ coin inn (x + x)
freshCoins = coin + fresh coin
letFresh = let x = fresh coin in x + x
twoWayPair = bind x ⇐ (0 ⁇ 0) inn pair x x
TEXT
  echo "ca12h: the expectations rest on the source language alone, and the text is the one they were written from"
}

# fault <name> <module that must be refused> <text of the refusal> <modules that must be accepted>...
fault() {
  local name=$1 refused=$2 text=$3 m out; shift 3
  copy "$tmp/$name"; cd "$tmp/$name"
  patch -p1 -s < "$here/ca12h/faults/$name.patch" || fail "$name: the fault was not put in"
  for m; do out=$(agda "$m.agda" 2>&1) || fail "$name: $m finds the fault, which the report says it doesn't: $out"; done
  if out=$(agda "$refused.agda" 2>&1); then fail "$name: $refused accepts the fault"; fi
  grep -qF -- "$text" <<<"$out" || fail "$name: $refused is refused, but not because '$text': $out"
  echo "ca12h: $name: accepted by $# modules ($*); refused by $refused"
}

faults() {
  local p bad=0 running=()
  local old=(src/Kics/Examples src/Kics/Tests src/Translated src/Reuse)
  # Agreement finds the shift at the shared example `outerOfTwo` since step CA11J. Coverage imports it, and nothing else in the library notices.
  fault shift-source     src/Agreement 'outerOfTwoᴱ ≡' "${old[@]}" & running+=($!)
  fault shift-both       src/Agreement 'outerOfTwoᴱ ≡' "${old[@]}" & running+=($!)
  fault freshen-both     clients/CA12H/Entries  'sharedCoinᴱ ≡ Hand.sharedCoin' src/Kics/Examples & running+=($!)
  fault freshen-unmarked src/Kics/Examples      'a call that can choose occurs more than once' src/Link/Reify & running+=($!)
  for p in "${running[@]}"; do wait "$p" || bad=1; done
  [ "$bad" = 0 ] || fail "a fault did not come out as recorded"
}

case $part in apart) apart ;; faults) faults ;; all) (apart); (faults) ;; esac
echo "ca12h: $part passed"
