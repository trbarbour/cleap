#!/usr/bin/env bash
# Self-test of the CI checks: both must reject the fixtures in AuditFixtures/,
# so that a check that silently passes everything is caught. See doc/CHECKS.md.
#
# Usage: scripts/test-checks.sh [all|a|b]. CI runs the two halves as parallel jobs (K3 of doc/TASK-I7.md):
# a = sections 1 to 6 (about 220 s locally), b = sections 7 to the end (about 230 s). The halves share no
# state; each assumes the default targets are built.
set -euo pipefail
cd "$(dirname "$0")/.."

fail() { echo "test-checks: $*" >&2; exit 1; }

part=${1:-all}
case "$part" in
  all|a|b) ;;
  *) echo "usage: test-checks.sh [all|a|b]" >&2; exit 2 ;;
esac
in_part() { [ "$part" = all ] || [ "$part" = "$1" ]; }

if in_part a; then
# 1. The text check rejects every fixture file.
for f in AuditFixtures/Bad.lean; do
  if ./scripts/check-forbidden.sh "$f" >/dev/null 2>&1; then
    fail "check-forbidden.sh accepted $f"
  fi
done

# 1b. The exemption for experiment metaprograms is what lets them pass: checked directly, an
#     exempt file is rejected (it really uses `partial def`).
if ./scripts/check-forbidden.sh Experiments/Meta/LiftFun.lean >/dev/null 2>&1; then
  fail "check-forbidden.sh accepted Experiments/Meta/LiftFun.lean when named explicitly"
fi

if ./scripts/check-forbidden.sh Cleap/Meta/Lift.lean >/dev/null 2>&1; then
  fail "check-forbidden.sh accepted Cleap/Meta/Lift.lean when named explicitly"
fi

# 1b'. The development rule of TASK-A1 (V6) rejects each of the five classical forms in code,
#      and ignores them in comments.
set +e
./scripts/check-classical.sh AuditFixtures/ClassicalText.lean >/dev/null 2>/tmp/classical-out.txt
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "check-classical.sh accepted AuditFixtures/ClassicalText.lean"
n=$(grep -c '^AuditFixtures/ClassicalText.lean:' /tmp/classical-out.txt || true)
[ "$n" -eq 5 ] || fail "check-classical.sh reported $n of the 5 classical uses in the fixture"
./scripts/check-classical.sh AuditFixtures/ClassicalComments.lean >/dev/null \
  || fail "check-classical.sh rejected classical principles named only in comments"

# 1b''. Step G10.4 (Y7, CG1): the guard-order check rejects PR 273's shape and accepts the tree.
if ./scripts/check-guard-order.sh scripts/fixtures/guard-order-bad/Bad.lean >/dev/null 2>&1; then
  fail "check-guard-order.sh accepted scripts/fixtures/guard-order-bad/Bad.lean"
fi
./scripts/check-guard-order.sh >/dev/null || fail "check-guard-order.sh rejected the tree"

# 1c. The import-only compatibility check (S3, doc/TASK-3y.md) rejects modules that differ.
tmp=$(mktemp -d)
cp -r scripts CleapCompat "$tmp"/
echo "def extra := 0" >> "$tmp/CleapCompat/Without.lean"
if (cd "$tmp" && ./scripts/check-compat.sh >/dev/null 2>&1); then
  fail "check-compat.sh accepted modules that differ"
fi
rm -rf "$tmp"

# 2. The audit reports exactly the expected violations, and exits 1.
lake build AuditFixtures audit >/dev/null
set +e
lake -q exe audit --axiom-free AuditFixtures.AxiomFree AuditFixtures \
  >/dev/null 2>/tmp/audit-actual.txt
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "audit exited with $rc on the fixtures, expected 1"
diff -u AuditFixtures/expected-audit.txt /tmp/audit-actual.txt \
  || fail "audit output differs from AuditFixtures/expected-audit.txt"

# 2b. Rule R9 against the self-test's exception list (TASK-A1, V4): a theorem needing
#     Classical.choice through a listed root but not itself listed fails, an unknown name on
#     the list fails, and a stale entry gives a warning. Exit code 1.
set +e
lake -q exe audit --self-test-exceptions --axiom-free AuditFixtures.AxiomFree AuditFixtures \
  >/tmp/audit-exc-out.txt 2>&1
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "audit exited with $rc on the self-test exception list, expected 1"
grep '^R9' /tmp/audit-exc-out.txt | diff -u AuditFixtures/expected-exceptions.txt - \
  || fail "R9 output differs from AuditFixtures/expected-exceptions.txt"

# 3. Bad arguments exit 2.
set +e
lake -q exe audit --bogus >/dev/null 2>&1
rc=$?
set -e
[ "$rc" -eq 2 ] || fail "audit exited with $rc on a bad option, expected 2"

# 4. Step E4 (doc/TASK-E4.md C11): the import check on the inventory, end to end, on a scratch copy
#    of the tree (only headers are read, so nothing is built there). Each case must fail, naming
#    what it names.
expect_inventory() {  # $1: case, $2: text the failure must contain
  set +e
  out=$(lake -q exe inventory "$scratch" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "inventory $1: exited with $rc, expected 1"
  grep -qF "$2" <<<"$out" || fail "inventory $1: the failure does not name $2: $out"
}
fresh_scratch() {
  rm -rf "$scratch"; mkdir -p "$scratch"
  tar --exclude=./.lake --exclude=./.git --exclude=./scripts -cf - . | tar -xf - -C "$scratch"
}
scratch=$(mktemp -d)
fresh_scratch
lake -q exe inventory "$scratch" >/dev/null || fail "inventory rejected an unchanged copy of the tree"
# C1: a new module in no category.
printf 'import Cleap.Bridge.Encoding\n' > "$scratch/Cleap/Bridge/E4Unlisted.lean"
expect_inventory C1 "H2: Cleap.Bridge.E4Unlisted is in no category"
fresh_scratch
# C2: a reusable-bridge module made to import an example.
sed -i '1i import Cleap.Bridge.B4Tests' "$scratch/Cleap/Bridge/PairCase.lean"
expect_inventory C2 "H3: Cleap.Bridge.PairCase (reusable bridge) imports Cleap.Bridge.B4Tests (example)"
fresh_scratch
# C3: a source module made to import a runtime module: refused by the table and by CS1.
sed -i '1i import KicsLean.Core' "$scratch/Cleap/Source/Syntax.lean"
expect_inventory C3 "H3: Cleap.Source.Syntax (source) imports KicsLean.Core (runtime)"
if ./scripts/check-source-deps.sh "$scratch" >/dev/null 2>&1; then
  fail "check-source-deps.sh accepted a source module importing KicsLean.Core (C3)"
fi
fresh_scratch
# C12 after E4.5: the excepted edge is gone with its entry, so the runtime's old edge to the milestone
# fails like any other, and so does a second runtime module importing the same example. (The stale
# entry and the excepted edge itself are tested on synthetic trees in `Audit/InventoryTests.lean`.)
sed -i '1i import KicsLean.ReferenceMilestone' "$scratch/KicsLean/OpenAnswer.lean"
expect_inventory C12a "H3: KicsLean.OpenAnswer (runtime) imports KicsLean.ReferenceMilestone (example)"
fresh_scratch
sed -i '1i import KicsLean.ReferenceMilestone' "$scratch/KicsLean/Sorts.lean"
expect_inventory C12b "H3: KicsLean.Sorts (runtime) imports KicsLean.ReferenceMilestone (example)"
# Step E6.1: a module outside the audit's own that writes the audit's record of what it checked.
fresh_scratch
printf 'import Cleap.Meta.Ext\nopen Lean in\nrun_cmd Cleap.Meta.%s .gate #[`forged]\n' "record""Checked" \
  > "$scratch/Cleap/Bridge/E6Forged.lean"
set +e
out=$(lake -q exe inventory "$scratch" 2>&1)
set -e
# The new module is also unclassified (H2); the check of writers names it regardless.
grep -qF "E6: Cleap.Bridge.E6Forged names" <<<"$out" \
  || fail "inventory did not name a module that writes the audit's record (E6.1): $out"
rm -rf "$scratch"

# 5. The audit's inventory (E4.3, C4, C6), against the built environment: a job that misses modules
#    fails, naming a generated name and its module; a job that imports a fixture fails.
set +e
out=$(lake -q exe coverage --job Cleap.Bridge.V5Client 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a job that misses modules (C4)"
grep -qF "(recorded in Cleap.Bridge.V7Client) is checked by no audit job" <<<"$out" \
  || fail "coverage did not name a missing generated name of Cleap.Bridge.V7Client (C4)"
set +e
out=$(lake -q exe coverage --job CleapTests 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a job that imports a fixture (C6)"
grep -qF "C6: the audit job CleapTests imports the fixture Cleap.Tests.AuditSelfTest" <<<"$out" \
  || fail "coverage did not name the fixture in the job (C6)"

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
  { echo 'import Cleap.Bridge.G4Query'; echo 'import Cleap.Bridge.B8Client'; cat; cat <<'LEAN'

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
# E10 T5: a bridge-class instance on an owned lift outside the owner's listed bridge part: refused.
set +e
out=$(lake -q exe coverage --owner-scan Cleap.Tests.E10RogueBridge 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "the owner scan accepted a bridge-class instance outside the owner's bridge part (E10 T5)"
grep -qF "rogueHolePair" <<<"$out" || fail "the owner scan did not name the rogue bridge instance (E10 T5): $out"
# E11 T1, T2 (doc/TASK-E11.md D4): the number lift is owned; a runtime-class and a competing
# bridge-class instance on `N.L` outside the owner are refused, alone and in a client that imports the
# owner's bridge part, in both import orders.
for m in Cleap.Tests.E11RogueNumber Cleap.Tests.E11ClientAB Cleap.Tests.E11ClientBA; do
  set +e
  out=$(lake -q exe coverage --owner-scan "$m" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "the owner scan accepted instances on N.L outside its owner in $m (E11 T1, T2)"
  grep -qF "rogueHoleN" <<<"$out" || fail "the owner scan did not name the competing number instance in $m (E11 T2): $out"
  grep -qF "rogueEmbed" <<<"$out" || fail "the owner scan did not name the runtime instance on N.L in $m (E11 T1): $out"
done

# E13 T2 (doc/TASK-E13.md S3): the whole-tree check refuses competing providers of a derived lemma,
# with the same message in both import orders (the fixtures run `#provider_check` themselves too).
for m in Cleap.Tests.E13JointAB Cleap.Tests.E13JointBA; do
  set +e
  out=$(lake -q exe coverage --expect "$m" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "coverage accepted competing providers in $m (E13 T2)"
  grep -qF 'E13: `Cleap.Tests.E13Base.tw.toRef_rec` has more than one provider: registered in [Cleap.Tests.E13ProvA], derived in [Cleap.Tests.E13ProvA, Cleap.Tests.E13SibB]' <<<"$out" \
    || fail "coverage did not name both providers in $m (E13 T2): $out"
done

# E14 T1 (doc/TASK-E14.md S1): a third module that derives the claims B7's two tests derive on purpose.
set +e
out=$(lake -q exe coverage --expect Cleap.Tests.E14ThirdB7Joint 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a third derivation of B7's claims (E14 T1)"
grep -qF 'E14: `Cleap.Bridge.B7Base.b7q.certified` is derived in [Cleap.Bridge.B7Names, Cleap.Bridge.B7NamesOne, Cleap.Tests.E14ThirdB7], but the exception lists [Cleap.Bridge.B7Names, Cleap.Bridge.B7NamesOne] only' <<<"$out" \
  || fail "coverage did not name the third deriving module (E14 T1): $out"

fi  # part a

if in_part b; then
# 7. Step E6 (doc/TASK-E6.md T1–T3): expected against checked; generated types.
# T1: the gate job omitted from the jobs, AuditAll (which imports the same gated modules) kept:
#     coverage fails, naming the unchecked gates and the bypasses no gate job pins.
set +e
out=$(lake -q exe coverage --job Cleap.Bridge.AuditAll 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted the jobs without the gate job (T1)"
grep -qF "E6: gate Cleap.Tests.Exhibits.zero2.countGate (recorded in Cleap.Tests.CapsuleCount) is checked by no audit job" <<<"$out" \
  || fail "coverage did not name an unchecked gate (T1): $out"
grep -qF "gate 6 expected / 0 examined" <<<"$out" || fail "coverage did not count the gates (T1): $out"
# T2: a fixture with a recorded gate, imported by a job that doesn't run the gate audit: fails (Q2);
#     the same job with the gate audit passes.
set +e
out=$(lake -q exe coverage --expect Cleap.Tests.E6GateFixture --job Cleap.Tests.E6GateJob 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a job that imports a gate and doesn't audit it (T2)"
grep -qF "E6: gate Cleap.Tests.E6GateFixture.e6g.countGate (recorded in Cleap.Tests.E6GateFixture) is checked by no audit job" <<<"$out" \
  || fail "coverage did not name the gate the job imports and doesn't audit (T2): $out"
lake -q exe coverage --expect Cleap.Tests.E6GateFixture --job Cleap.Tests.E6GateJobGated >/dev/null \
  || fail "coverage rejected the job that does audit the gate (T2's control)"
# A bypass declared after the gate audit in the job: not covered by the audit's report (Codex, PR 202).
set +e
out=$(lake -q exe coverage --expect Cleap.Tests.E6GateJobLate --job Cleap.Tests.E6GateJobLate 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a bypass declared after the gate audit"
grep -qF "E6: \`Cleap.Tests.E6GateJobLate.lateBypass\` uses the count gate without \`count_gate\` and no job's \`#count_gate_audit\` reported it when it ran" <<<"$out" \
  || fail "coverage did not name the bypass declared after the gate audit: $out"
tmp=$(mktemp -d)
# T3a: a generator that emits a lifted inductive type and doesn't record it in generatedTypeExt.
cat > "$tmp/E6T3a.lean" <<'LEAN'
import Audit.Registration
open Lean Elab Command
elab "#e6t3a_gen" : command => do
  elabCommand (← `(inductive $(mkIdent `E6T3a) where | $(mkIdent `a):ident | $(mkIdent `b):ident))
  elabCommand (← `(def $(mkIdent `e6t3af) (x : $(mkIdent `E6T3a)) : Nat :=
    $(mkIdent `E6T3a.casesOn) (motive := fun _ => Nat) x 0 1))
  modifyEnv fun env => Cleap.Meta.liftedTypeExt.addEntry env (`E6Src,
    { orig := `E6Src, lifted := `E6T3a, ctors := #[], numParams := 0, narrow := `e6t3af, embed := `e6t3af })
  Cleap.Meta.recordGenerated #[`e6t3af]
#registration_check excluded e6t3aGen in
#e6t3a_gen
LEAN
set +e
out=$(lake -q env lean "$tmp/E6T3a.lean" 2>&1)
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "the registration check accepted a generated type left out of generatedTypeExt (T3)"
grep -qF "TYPE NOT RECORDED E6T3a" <<<"$out" || fail "the registration check did not name the unrecorded type (T3): $out"
# T3b: a generator that records its inductive type, whose constructor is not safe.
cat > "$tmp/E6T3b.lean" <<'LEAN'
import Audit.Types
open Lean Elab Command
elab "#e6t3b_gen" : command => do
  elabCommand (← `(unsafe inductive $(mkIdent `E6T3b) where | $(mkIdent `mk):ident (f : Nat → Nat)))
  Cleap.Meta.recordGeneratedTypes #[`E6T3b]
#e6t3b_gen
#audit_type_decls E6T3b
LEAN
set +e
out=$(lake -q env lean "$tmp/E6T3b.lean" 2>&1)
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "the type audit accepted a recorded type whose constructor is not safe (T3)"
grep -qF "T4 E6T3b.mk: unsafe" <<<"$out" || fail "the type audit did not name the constructor (T3): $out"
rm -rf "$tmp"

# 8. Step E7 (doc/TASK-E7.md T2): the ordinary jobs allow no count-gate bypass. The fixture with the
#    three deliberate bypasses, put where the ordinary jobs are held to it: coverage fails, naming each
#    (whatever any pin says). Its own run of the gate audit reports them (pinned in the fixture).
set +e
out=$(lake -q exe coverage --expect Cleap.Tests.E7GateBypass 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage with the ordinary jobs accepted a count-gate bypass (E7 T2)"
for b in bypassFixture consumeFixture transportFixture; do
  grep -qF "E7: \`Cleap.Tests.E7GateBypass.$b\` (in Cleap.Tests.E7GateBypass) uses the count gate without \`count_gate\`; the ordinary audit jobs allow no bypass" <<<"$out" \
    || fail "coverage did not name the bypass $b under the ordinary jobs (E7 T2): $out"
done

# 9. Step E8 (doc/TASK-E8.md H1, acceptance 1): no generator rolls back by hand. Only the shared
#    wrapper (Cleap/Meta/Atomic.lean) sets the environment back; a generator that catches a kernel
#    error and carries on would keep Lean's recovery axiom. Code lines only (comments ignored).
hand=$(grep -nE '\bsetEnv\b' Cleap/Meta/*.lean Cleap/Bridge/GraphGen.lean \
  | grep -v '^Cleap/Meta/Atomic.lean:' | grep -vE '^[^:]+:[0-9]+:\s*--' || true)
[ -z "$hand" ] || fail "a generator restores the environment by hand, outside Cleap/Meta/Atomic.lean (E8 H1): $hand"

# 10. Step E9 (doc/TASK-E9.md W5, T5): the test-only options are set only in fixture modules. The
#     injection options (`cleap.test.*`, Cleap/Meta/Atomic.lean; P16's walk order, Cleap/Meta/Keys.lean) and V14's cancellation mutant
#     (`logic.pairSource.mutantDropCancelled`, Cleap/Meta/PairEnvEmit.lean) may be declared and read in
#     library modules; a `set_option`, a `.set` or a raw option name of theirs appears only in the
#     files below (and the declaring module may only declare them, or clear `injectFailure` for the
#     inner work). A guard against accident, not a proof: a client can still set an option, and a
#     mutant still passes through ordinary proof checking (doc/CHECKS.md).
test_option_setters=(
  Cleap/Meta/Atomic.lean            # declares the injection options; clears injectFailure inside
  Cleap/Bridge/E8Rollback.lean      # the rollback check sets an injection for its fixture
  Cleap/Bridge/E8Tests.lean
  Cleap/Bridge/E9Tests.lean
  Cleap/Bridge/P16Tests.lean        # step P16: the walk's order (T1) and the group retry
  Cleap/Bridge/P17Tests.lean        # step P17: walk order (T2), heartbeat limit (T3), captured retry
  Cleap/Tests/P17Fault.lean         # step P17 T3: an injected generator fault
  Cleap/Bridge/P19Tests.lean        # step P19 T2, T6: injected faults per connection, and the retry
  Cleap/Bridge/V14Tests.lean
  Cleap/Bridge/G6Tests.lean         # step G6.4 T3: the covers request's "readers" checkpoint
  Cleap/Bridge/G7Tests.lean         # step G7 T5 (mutant) and T6 (injected "readers" failure, retry)
  Cleap/Bridge/G10Choice.lean       # step G10 T4: the mutant that splits a shared choice's root
)
# Prints the offending lines of the given files (code lines only; comments ignored).
test_option_settings() {
  local f
  for f in "$@"; do
    local allowed=0 a
    for a in "${test_option_setters[@]}"; do [ "$f" = "$a" ] && allowed=1; done
    [ "$allowed" -eq 1 ] && continue
    grep -nHE 'set_option[[:space:]]+(cleap\.test\.|logic\.pairSource\.mutant)|(cleap\.test\.[A-Za-z]+|mutantDropCancelled|mutantSplitChoiceRoot)\.set\b|`(cleap\.test\.|logic\.pairSource\.mutant)' "$f" \
      | grep -vE '^[^:]+:[0-9]+:[[:space:]]*--' || true
  done
}
# Declarations only in the declaring modules.
test_option_declarations() {
  grep -nHE 'register_option[[:space:]]+(cleap\.test\.|logic\.pairSource\.mutant)' "$@" \
    | grep -vE '^(Cleap/Meta/Atomic\.lean|Cleap/Meta/Keys\.lean|Cleap/Meta/PairEnvEmit\.lean):' || true
}
mapfile -t lean_files < <(git ls-files '*.lean')
bad=$(test_option_settings "${lean_files[@]}")
[ -z "$bad" ] || fail "a test-only option is set outside the fixture modules (E9 W5): $bad"
bad=$(test_option_declarations "${lean_files[@]}")
[ -z "$bad" ] || fail "a test-only option is declared outside its declaring module (E9 W5): $bad"
# T5: a fixture copy in a library module's place is caught (the copy's path is not on the list).
tmp=$(mktemp -d)
mkdir -p "$tmp/Cleap/Meta"
grep -E 'set_option[[:space:]]+cleap\.test\.' Cleap/Bridge/E8Tests.lean | head -1 > "$tmp/Cleap/Meta/Leak.lean"
[ -s "$tmp/Cleap/Meta/Leak.lean" ] || fail "the E9 T5 fixture found no injection setting to copy in Cleap/Bridge/E8Tests.lean"
bad=$(cd "$tmp" && test_option_settings Cleap/Meta/Leak.lean)
[ -n "$bad" ] || fail "the test-only option check accepted a library module that sets an injection option (E9 T5)"
printf 'set_option logic.pairSource.mutantDropCancelled true in\n' > "$tmp/Cleap/Meta/Leak.lean"
bad=$(cd "$tmp" && test_option_settings Cleap/Meta/Leak.lean)
[ -n "$bad" ] || fail "the test-only option check accepted a library module that sets the cancellation mutant (E9 T5)"
printf -- '-- set_option cleap.test.injectFailure true in\n' > "$tmp/Cleap/Meta/Leak.lean"
bad=$(cd "$tmp" && test_option_settings Cleap/Meta/Leak.lean)
[ -z "$bad" ] || fail "the test-only option check rejected a comment (E9 T5): $bad"
rm -rf "$tmp"

# 11. Step G6 (doc/TASK-G6.md T1): the graph commands give the same messages whichever of the two
#     route modules is imported first. The two fixtures are the same file but for their imports, the
#     line that names the order, and the namespace; their pinned messages must agree.
norm_order() { sed -e 's/G6Order[AB]/G6OrderX/g' "$1" | grep -vE '^import |^# Cleap\.Bridge\.G6OrderX: |^doc/TASK-G6\.md T1\.'; }
diff <(norm_order Cleap/Bridge/G6OrderA.lean) <(norm_order Cleap/Bridge/G6OrderB.lean) >/dev/null \
  || fail "the two import orders of the graph modules give different messages (G6 T1)"
[ "$(grep -m2 '^import ' Cleap/Bridge/G6OrderA.lean | tr '\n' ' ')" != "$(grep -m2 '^import ' Cleap/Bridge/G6OrderB.lean | tr '\n' ' ')" ] \
  || fail "the G6 T1 fixtures import the route modules in the same order"

# 12. Step P17.3 (doc/TASK-P17.md S6, S7, T5, acceptance 3): the keys inventory as local facts.
#     T5: two branches that each add a program without keys to a different module merge their pins
#     without conflict (a scripted merge in a hermetic repository). Acceptance 3: the coverage
#     tool's check of the keys pins is non-vacuous: a pin with a wrong local reason fails.
tmp=$(mktemp -d)
(
  set -e
  cd "$tmp"
  export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null HOME="$tmp"
  git init -q -b base .
  git config user.email t@example.invalid
  git config user.name t
  mkdir -p Audit/pins/keys
  printf 'A.c.L: missing proof: the walk fails\n' > Audit/pins/keys/A.pin
  printf 'B.h.L: missing proof: no key lemmas: type `List.L`\n' > Audit/pins/keys/B.pin
  git add -A && git commit -qm base
  git checkout -qb one
  printf 'A.c.L: missing proof: the walk fails\nA.d.L: missing proof: a resource limit\n' > Audit/pins/keys/A.pin
  git commit -qam one
  git checkout -q base
  git checkout -qb two
  printf 'B.h.L: missing proof: no key lemmas: type `List.L`\nB.k.L: inapplicable: a query without a supply\n' > Audit/pins/keys/B.pin
  printf 'C.q.L: missing proof: the walk fails\n' > Audit/pins/keys/C.pin
  git add -A && git commit -qm two
  git merge -q --no-edit one
  grep -qx 'A.d.L: missing proof: a resource limit' Audit/pins/keys/A.pin
  grep -qx 'B.k.L: inapplicable: a query without a supply' Audit/pins/keys/B.pin
  [ -f Audit/pins/keys/C.pin ]
) || fail "two branches adding programs without keys to different modules did not merge their pins cleanly (P17 T5)"
rm -rf "$tmp"
# Acceptance 3: a copy of the pins with one keys pin's reason changed.
tmp=$(mktemp -d)
cp -r Audit/pins "$tmp/pins"
pin=$(ls "$tmp"/pins/keys/*.pin | head -1)
[ -n "$pin" ] || fail "no keys pin to doctor (P17 acceptance 3)"
sed -i '1s/: [^:]*$/: a wrong local reason/' "$pin"
set +e
out=$(lake -q exe coverage --pin-root "$tmp/pins" 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a keys pin with a wrong local reason (P17 acceptance 3)"
grep -qF "$(basename "$pin")" <<<"$out" || fail "coverage did not name the doctored keys pin (P17 acceptance 3): $out"
rm -rf "$tmp"

echo "test-checks: the checks of sections 7 to 12 reject their fixtures"
./scripts/check-source-deps.sh --self-test  # D1, D2 of doc/TASK-S1.md (CS1)
./scripts/check-owner-imports.sh --self-test  # O8 of doc/TASK-B7.md (CO1)
./scripts/check-trace.sh --self-test  # integration rule 3 (CT2)
python3 scripts/gen-e3-company.py --check  # C4 of doc/TASK-E3.md: the company modules match the clients

# CB1 (doc/CHECKS.md): the Lake store pruner keeps exactly the live set, each kept mapping agreeing with the
# live file; a second run changes nothing; every refusal leaves the store unchanged.
tmp=$(mktemp -d)
cb_store() {  # a store with a module, an object file, an executable and one dead entry
  rm -rf "$tmp/s"; mkdir -p "$tmp/s/outputs/KicsLean" "$tmp/s/artifacts"
  for a in m.olean m.ilean m.c x.o exe old.olean; do echo "$a" > "$tmp/s/artifacts/$a"; done
  echo '{"o":["m.olean"],"i":"m.ilean","c":"m.c"}' > "$tmp/s/outputs/KicsLean/mmmm.json"
  echo '"x.o"' > "$tmp/s/outputs/KicsLean/xxxx.json"
  echo '"exe"' > "$tmp/s/outputs/KicsLean/eeee.json"
  echo '{"o":["old.olean"],"i":"m.ilean","c":"m.c"}' > "$tmp/s/outputs/KicsLean/dead.json"
}
cb_listing() { (cd "$tmp/s" && find . -type f | sort | xargs cat | sha256sum; find . -type f | sort); }
cb_live() { { echo '"2025-09-10"'; printf '%s\n' "$@"; } > "$tmp/live.jsonl"; }
cb_good=('["mmmm",{"o":["m.olean"],"i":"m.ilean","c":"m.c"}]' '["xxxx","x.o"]' '["eeee","exe"]')
cb_store; cb_live "${cb_good[@]}" "${cb_good[0]}"   # an identical repeated entry is allowed
python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" >/dev/null || fail "CB1: the pruner failed on a good store"
[ "$(ls "$tmp/s/artifacts" | tr '\n' ' ')" = "exe m.c m.ilean m.olean x.o " ] \
  || fail "CB1: the pruner kept the wrong artifacts: $(ls "$tmp/s/artifacts" | tr '\n' ' ')"
[ "$(ls "$tmp/s/outputs/KicsLean" | tr '\n' ' ')" = "eeee.json mmmm.json xxxx.json " ] \
  || fail "CB1: the pruner kept the wrong mappings"
before=$(cb_listing)
out=$(python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl") || fail "CB1: a second prune failed"
grep -qF "dropped 0 mappings and 0 artifacts" <<<"$out" || fail "CB1: a second prune dropped something: $out"
[ "$(cb_listing)" = "$before" ] || fail "CB1: a second prune changed the store"
cb_refuses() {  # $1: what; the rest: live entries. The prune must exit 1 and leave the store as it was.
  local what=$1; shift
  cb_store; [ -n "${CB_EXTRA:-}" ] && eval "$CB_EXTRA"
  cb_live "$@"; local before; before=$(cb_listing)
  set +e; python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" >/dev/null 2>&1; local rc=$?; set -e
  [ "$rc" -eq 1 ] || fail "CB1: the pruner accepted $what (exit $rc)"
  [ "$(cb_listing)" = "$before" ] || fail "CB1: the pruner changed the store although it refused $what"
}
cb_refuses "a live file with no mappings"
cb_refuses "a mapping whose stored outputs differ from the live file's" '["mmmm",{"o":["old.olean"],"i":"m.ilean","c":"m.c"}]'
cb_refuses "a live entry naming a different artifact than the store" '["xxxx","exe"]'
cb_refuses "null outputs" '["xxxx",null]'
cb_refuses "an input listed twice with different outputs" '["xxxx","x.o"]' '["xxxx","exe"]'
cb_refuses "a live mapping missing from the store" '["nnnn","x.o"]'
cb_refuses "a path in place of a file name" '["xxxx","../x.o"]'
cb_refuses "module outputs with an unknown key" '["mmmm",{"o":["m.olean"],"i":"m.ilean","c":"m.c","z":"x.o"}]'
cb_refuses "module outputs with an empty olean list" '["mmmm",{"o":[],"i":"m.ilean","c":"m.c"}]'
# Empty outputs: Lake 4.25 writes none (a module always has an olean, ilean and C file; any other target one
# artifact), so each empty shape is refused (I6 C4).
cb_refuses "an empty file name as outputs" '["xxxx",""]'
cb_refuses "an empty object as outputs" '["mmmm",{}]'
cb_refuses "an empty list as outputs" '["xxxx",[]]'
cb_refuses "module outputs missing their C file" '["mmmm",{"o":["m.olean"],"i":"m.ilean"}]'
CB_EXTRA='rm "$tmp/s/artifacts/x.o"' cb_refuses "a live artifact missing from the store" "${cb_good[@]}"
CB_EXTRA='mkdir -p "$tmp/s/outputs/Other"' cb_refuses "a store with two scopes" "${cb_good[@]}"
cb_store; { echo '"1999-01-01"'; printf '%s\n' "${cb_good[@]}"; } > "$tmp/live.jsonl"
set +e; python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" >/dev/null 2>&1; rc=$?; set -e
[ "$rc" -eq 1 ] || fail "CB1: the pruner accepted a live file of another schema version"
rm -rf "$tmp"

# CB1: verdict equivalence of the Lake store on a scratch package (scripts/test-lake-store.sh, about 10 s).
./scripts/test-lake-store.sh >/dev/null || fail "test-lake-store.sh failed"
fi  # part b

echo "test-checks: part $part passed"
