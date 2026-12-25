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
# C3, C3b (step I39): `#registration_complete` refuses an entry point with no fixture, and a generator
# module it doesn't see. It runs in Cleap/Bridge/E9Tests.lean, so the file under test has that module's
# imports, its one fixture outside the libraries' fixtures, and the check. The other fixtures are imported
# and not copied: a copy has another module name, other options and, in time, too few imports.
{ grep '^import ' Cleap/Bridge/E9Tests.lean; cat <<'LEAN'

#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairShape in
#logic_pair_shape Cleap.Bridge.P11Query.qa.L

#registration_complete
LEAN
} > "$tmp/E5ok.lean"
# The control: without it, a refusal below would show nothing.
out=$(lake -q env lean "$tmp/E5ok.lean" 2>&1) \
  || fail "#registration_complete refuses the unmodified fixtures, so C3 would show nothing: $out"
# $1: the changed file; $2: the one fault for which it must be refused.
refused_only() {
  local out rc=0
  out=$(lake -q env lean "$1" 2>&1) || rc=$?
  [ "$rc" -ne 0 ] || fail "#registration_complete accepted the file without: $2 (C3)"
  [ "$(grep -c ': error' <<<"$out")" -eq 1 ] && grep -qF 'error: registration: 1 fault(s)' <<<"$out" \
    && grep -qF "$2" <<<"$out" || fail "C3: expected this fault alone: $2; found: $out"
}
# C3: the one fixture records nothing.
sed 's/^#registration_check command /#registration_check excluded /' "$tmp/E5ok.lean" > "$tmp/E5C3.lean"
refused_only "$tmp/E5C3.lean" 'J3: the generator command `Cleap.Meta.PairEnvEmit.elabLogicPairShape` has no registration fixture'
# C3b: one generator module isn't imported. If another import comes to bring it in, this fails: take another.
grep -v '^import Cleap.Bridge.BagObserve$' "$tmp/E5ok.lean" > "$tmp/E5C3b.lean"
refused_only "$tmp/E5C3b.lean" 'J3: the generator module `Cleap.Bridge.BagObserve` is not imported here'
rm -rf "$tmp"
# C4: the rogue instance's module, scanned on its own, fails, naming the instance.
set +e
out=$(lake -q exe coverage --owner-scan Cleap.Tests.E5RogueInstance 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "the owner scan accepted an instance on an owned lift outside its owner (C4)"
grep -qF "rogueNonDet" <<<"$out" || fail "the owner scan did not name the rogue instance (C4): $out"
