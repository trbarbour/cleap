#!/usr/bin/env bash
# Step CA12F: two faults inside the generator that show only in calls of three or more arguments. Not part of the check.
#
#     agda/ca12f/faults.sh            both, at the same time; about three minutes
#
# Each is put into a copy of Kics.Lift. Replaying a registry can't find it, since it is made twice, and the library's own
# evidence (Coverage) has no such call, so both must be accepted. CA12F.Programs must be refused at the named program.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca12f/faults.sh")"
fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
export LANG=C.UTF-8 LC_ALL=C.UTF-8

fail() { echo "ca12f: $*" >&2; exit 1; }

# fault <name> <lines changed> <the program whose translation must be refused> <sed expression>...
fault() {
  local name=$1 changed=$2 want=$3 out expressions=(); shift 3
  for e; do expressions+=(-e "$e"); done
  mkdir "$tmp/$name"; cd "$tmp/$name"
  cp -r "$here/src" "$here/clients" "$here/cleap-agda.agda-lib" .; mkdir -p test/refused
  sed -i "${expressions[@]}" src/Kics/Lift.agda
  [ "$(diff "$here/src/Kics/Lift.agda" src/Kics/Lift.agda | grep -c '^>')" = "$changed" ] || fail "the fault '$name' was not put in"
  out=$(agda src/Coverage.agda 2>&1) || fail "$name: the library's own evidence finds it: $out"
  if out=$(agda clients/CA12F/Programs.agda 2>&1); then fail "$name: CA12F.Programs accepts it"; fi
  grep -qF "$want" <<<"$out" || fail "$name: refused, but not at $want: $out"
  echo "$name: accepted by replay and by the library's evidence, refused at the proof about `$want`"
}

# The third argument and those after it get the supply of the second.
fault same-supply 4 'freshFourᴸ s' \
  's/^goLeft goRight under : Place → Place$/onward : Place → Place\nonward (place k (true ∷ true ∷ p)) = place k (true ∷ true ∷ p)\nonward (place k p) = place k (true ∷ p)\n&/' \
  's/^\(  liftTerm Γ (goLeft p) a >>=ʳ λ aᴸ → liftArgs Γ (\)goRight p) as/\1onward p) as/' & one=$!
# The first two arguments of a call with at least three are exchanged.
fault exchanged 5 'turnedᴸ s' \
  's/^liftTerm : Env → Place → Term → Result Term$/turned : List (Arg Term) → List (Arg Term)\nturned (a ∷ b ∷ c ∷ as) = b ∷ a ∷ c ∷ as\nturned as = as\n\n&/' \
  's/^\( *inr (def fᴸ (vArg (supplyTerm (goLeft p)) ∷ \)asᴸ))/\1turned asᴸ))/' & two=$!
wait "$one" && wait "$two"
