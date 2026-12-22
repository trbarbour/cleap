# group: b
. scripts/checks-lib.sh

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
