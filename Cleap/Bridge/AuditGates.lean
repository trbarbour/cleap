import Cleap.Bridge.AuditAll
import Cleap.Meta.CountGate

/-!
# Cleap.Bridge.AuditGates: the count gate's audit job (step E6.1)

doc/TASK-E6.md Q1, Q2; REPORT-E5 F3. Until step E6 `lake exe coverage` compared only the names of
`generatedExt` and `generatedProofExt` with what the audit job imported, and the count gate's
declarations (`gateDeclExt`) were audited only where a test happened to run `#count_gate_audit`. This
job runs it over the environment of `Cleap.Bridge.AuditAll` (every module with names to audit, which
the coverage check requires), and the command records every declared gate it checked. The coverage
check then compares the gates recorded anywhere in the inventory with the gates this job reports, and
requires every bypass found in the main environment to be one this job's pin lists.

Omitting this job from `Audit.Inventory.auditJobs` while keeping `AuditAll`, which imports the same
gated modules, fails coverage, naming each unchecked gate (T1, `scripts/test-checks.sh` §7).

**No bypass (step E7.2, doc/TASK-E7.md M2).** The list of gates made without `count_gate` is empty,
and the coverage check requires it to be: with the ordinary jobs, any bypass in the main environment,
or in this job's report, fails coverage, pinned or not. The deliberate bypasses of step C2c live in
the fixture `Cleap.Tests.E7GateBypass`, which no production module imports and whose own run of the
audit still reports them.
-/

/-- info: count gate audit: 6 gates declared by `count_gate`; made without it: [] -/
#guard_msgs in
#count_gate_audit
