#!/usr/bin/env bash
# Step I39: C3 and C3b of scripts/checks.d/060-E5-registration.sh with a control that must pass first.
# The proposed replacement (proposed.patch) and the tests of its own judge. About 15 s on a built tree.
# Run from any directory: bash scripts/i39/control.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail() { echo "i39: $*" >&2; exit 1; }

# The file under test: the imports of the module that runs the completeness check, its one fixture
# outside the libraries' fixtures, and the check. The fixtures themselves are imported, so they keep
# their module's name and the options they were built with.
fixture='#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairShape in'
clean() {
  grep '^import ' "$root/Cleap/Bridge/E9Tests.lean"
  printf '\n%s\n#logic_pair_shape Cleap.Bridge.P11Query.qa.L\n\n#registration_complete\n' "$fixture"
}

# From the root: elan picks the toolchain by the working directory, so `lake -d "$root"` isn't enough.
run() { rc=0; out=$(cd "$root" && lake -q env lean "$1" 2>&1) || rc=$?; }
accepted() { [ "$rc" -eq 0 ] && grep -qF 'every entry point of the generator has a passing' <<<"$out"; }
# Refused for the one reason `$1`, and for no other.
refused_only() {
  [ "$rc" -ne 0 ] && [ "$(grep -c ': error' <<<"$out")" -eq 1 ] &&
    grep -qF 'error: registration: 1 fault(s)' <<<"$out" && grep -qF "$1" <<<"$out"
}
c3='J3: the generator command `Cleap.Meta.PairEnvEmit.elabLogicPairShape` has no registration fixture'
c3b='J3: the generator module `Cleap.Bridge.BagObserve` is not imported here'

# The control: the unmodified file is accepted.
clean > "$tmp/clean.lean"
run "$tmp/clean.lean"
accepted || fail "the unmodified file is refused, so C3 and C3b would show nothing: $out"
echo "control: accepted"

# C3: one fixture that records nothing.
sed 's/^#registration_check command /#registration_check excluded /' "$tmp/clean.lean" > "$tmp/c3.lean"
[ "$(diff "$tmp/clean.lean" "$tmp/c3.lean" | grep -c '^>')" -eq 1 ] || fail "C3 must change one line"
run "$tmp/c3.lean"
refused_only "$c3" || fail "C3: not refused for the missing fixture alone: $out"
echo "C3: refused, for the missing fixture alone"

# C3b: one generator module that isn't imported.
grep -v '^import Cleap.Bridge.BagObserve$' "$tmp/clean.lean" > "$tmp/c3b.lean"
[ "$(diff "$tmp/clean.lean" "$tmp/c3b.lean" | grep -c '^<')" -eq 1 ] || fail "C3b must drop one line"
run "$tmp/c3b.lean"
refused_only "$c3b" || fail "C3b: not refused for the missing module alone: $out"
echo "C3b: refused, for the missing module alone"

# From here on, tests of the judge: each result must NOT count as C3 or C3b passing.
{ cat "$tmp/clean.lean"; echo '#check i39NoSuchName'; } > "$tmp/unrelated.lean"
run "$tmp/unrelated.lean"
[ "$rc" -ne 0 ] || fail "the unrelated error was accepted"
! refused_only "$c3" || fail "an unrelated error passed for C3"
! refused_only "$c3b" || fail "an unrelated error passed for C3b"
echo "unrelated error: refused by Lean, not taken for C3 or C3b"

{ cat "$tmp/c3.lean"; echo '#check i39NoSuchName'; } > "$tmp/both.lean"
run "$tmp/both.lean"
grep -qF "$c3" <<<"$out" || fail "the mixed case lost C3's message"
! refused_only "$c3" || fail "C3 beside an unrelated error passed for C3"
echo "C3 beside an unrelated error: not taken for C3"

# Outside the project Lean never reaches the check, yet the exit code is that of a refusal.
rc=0; out=$(cd / && lake -q env lean "$tmp/c3.lean" 2>&1) || rc=$?
[ "$rc" -ne 0 ] || fail "lake ran outside a project"
! refused_only "$c3" || fail "a failed start passed for C3"
cd / && run "$tmp/c3.lean"
refused_only "$c3" || fail "C3 from another directory: $out"
echo "wrong directory: a failed start isn't taken for C3; this script's own runs don't depend on it"

# A check that reports its faults without refusing: the fault this step's control exists to catch.
soft() {
  grep -v '^#registration_complete$' "$1"
  cat "$root/scripts/i39/soft.lean.txt"
}
soft "$tmp/c3.lean" > "$tmp/soft.lean"
run "$tmp/soft.lean"
grep -qF "$c3" <<<"$out" || fail "the lenient check lost C3's message: $out"
! refused_only "$c3" || fail "a check that doesn't refuse passed for C3"
echo "a check that reports and doesn't refuse: not taken for C3"

# The fixture restored, in place, is accepted again and prints what the control printed.
cp "$tmp/c3.lean" "$tmp/restored.lean"
sed -i 's/^#registration_check excluded /#registration_check command /' "$tmp/restored.lean"
cmp "$tmp/clean.lean" "$tmp/restored.lean" || fail "the restored file differs from the control"
run "$tmp/restored.lean"
accepted || fail "the restored file is refused: $out"
echo "fixture restored: accepted"
