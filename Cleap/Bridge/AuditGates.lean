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

The three gates made without `count_gate` are the deliberate fixtures of `Cleap.Tests.CapsuleCount`
(step C2c), which that module pins too.
-/

/--
info: count gate audit: 6 gates declared by `count_gate`; made without it: [Cleap.Tests.CapsuleCount.bypassFixture, Cleap.Tests.CapsuleCount.consumeFixture, Cleap.Tests.CapsuleCount.transportFixture]
-/
#guard_msgs in
#count_gate_audit
