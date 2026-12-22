# group: a
. scripts/checks-lib.sh

# E10 T5: a bridge-class instance on an owned lift outside the owner's listed bridge part: refused.
set +e
out=$(lake -q exe coverage --owner-scan Cleap.Tests.E10RogueBridge 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "the owner scan accepted a bridge-class instance outside the owner's bridge part (E10 T5)"
grep -qF "rogueHolePair" <<<"$out" || fail "the owner scan did not name the rogue bridge instance (E10 T5): $out"
