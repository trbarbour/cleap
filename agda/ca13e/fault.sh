#!/usr/bin/env bash
# Step CA13E, outside the pilot's check: the evidence for `upTo` against a fault inside the generator. In a copy,
# Kics.Lift gives each call the supply of the whole clause (the fault of the part `collision` of scripts/check.sh).
# The generator's replay accepts that. UpToAlone.agda must be accepted with the generator as it is, and refused with
# the fault, by the name of the equation at a successor.
#
#     agda/ca13e/fault.sh
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca13e/fault.sh")"
fi
fail() { echo "ca13e: $*" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
cp -r "$here/src" "$here/clients" "$here/test" "$here/cleap-agda.agda-lib" "$tmp/"
cd "$tmp"
agda clients/CA13E/UpToAlone.agda || fail "refused with the generator as it is"
lift=src/Kics/Lift.agda
sed -i -e 's/^goLeft goRight under : Place → Place$/whole : Place → Place\nwhole (place k _) = place k []\n&/' \
  -e 's/^\( *inr (def fᴸ (vArg (supplyTerm (\)goLeft p)/\1whole p)/' $lift
[ "$(diff "$here/$lift" $lift | grep -c '^>')" = 3 ] || fail "the fault was not put into $lift"
agda src/Kics/Examples.agda || fail "the faulty generator is refused by its own replay; the test shows nothing"
if out=$(agda clients/CA13E/UpToAlone.agda 2>&1); then fail "accepted with the fault"; fi
grep -qF 'the unfolding of upToᴸ at suc:' <<<"$out" || fail "refused, but not at the step: $out"
echo "ca13e: accepted with the generator, and refused with the fault at the equation of the step"
