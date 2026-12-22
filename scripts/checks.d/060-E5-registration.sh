# group: c
. scripts/checks-lib.sh

# 6. Step E5 (doc/TASK-E5.md C10): the registration check and the owner scan, from fixtures.
tmp=$(mktemp -d)
# C1: a synthetic generator that declares two names and records one fails, naming the other.
cat > "$tmp/E5C1.lean" <<'LEAN'
import Audit.Registration
open Lean Elab Command
elab "#e5c1_gen" : command => do
  elabCommand (← `(def $(mkIdent `e5c1Kept) : Nat := 1))
  elabCommand (← `(def $(mkIdent `e5c1Left) : Nat := 2))
  Cleap.Meta.recordGenerated #[`e5c1Kept]
#registration_check excluded e5c1Gen in
#e5c1_gen
LEAN
set +e
out=$(lake -q env lean "$tmp/E5C1.lean" 2>&1)
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "the registration check accepted a generator that leaves a declaration unrecorded (C1)"
grep -qF "REMAINDER e5c1Left" <<<"$out" \
  || fail "the registration check did not name the unrecorded declaration (C1): $out"
# Since step E9.1 `#registration_complete` runs in Cleap/Bridge/E9Tests.lean, which imports the fixtures
# of the generator modules outside the library list too. A scratch copy of the library's fixtures
# gets those imports, the one fixture E9Tests holds, and the completeness check at its end.
e9_complete() {
  { echo 'import Audit.Registration'; echo 'import Cleap.Bridge.G4Query'; echo 'import Cleap.Bridge.B8Client'; cat; cat <<'LEAN'

#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairShape in
#logic_pair_shape Cleap.Bridge.P11Query.qa.L

#registration_complete
LEAN
  }
}
# C3: a copy of the fixtures where one entry point's fixture records nothing fails, naming it.
sed 's/^#registration_check command Cleap.Meta.elabLogicTier in$/#registration_check excluded Cleap.Meta.elabLogicTier in/' \
  Cleap/Bridge/E5Registration.lean | e9_complete > "$tmp/E5C3.lean"
grep -qF "excluded Cleap.Meta.elabLogicTier" "$tmp/E5C3.lean" || fail "C3: the fixture to remove was not found"
set +e
out=$(lake -q env lean "$tmp/E5C3.lean" 2>&1)
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "#registration_complete accepted an entry point with no fixture (C3)"
grep -qF "J3: the generator command \`Cleap.Meta.elabLogicTier\` has no registration fixture" <<<"$out" \
  || fail "#registration_complete did not name the entry point with no fixture (C3)"
# C3b: a copy of the fixtures that doesn't import one generator module fails, naming the module.
grep -v '^import Cleap.Bridge.ReachSupp$' Cleap/Bridge/E5Registration.lean | e9_complete > "$tmp/E5C3b.lean"
set +e
out=$(lake -q env lean "$tmp/E5C3b.lean" 2>&1)
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "#registration_complete accepted fixtures that miss a generator module (C3)"
grep -qF "J3: the generator module \`Cleap.Bridge.ReachSupp\` is not imported here" <<<"$out" \
  || fail "#registration_complete did not name the generator module it doesn't see (C3)"
rm -rf "$tmp"
# C4: the rogue instance's module, scanned on its own, fails, naming the instance.
set +e
out=$(lake -q exe coverage --owner-scan Cleap.Tests.E5RogueInstance 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "the owner scan accepted an instance on an owned lift outside its owner (C4)"
grep -qF "rogueNonDet" <<<"$out" || fail "the owner scan did not name the rogue instance (C4): $out"
