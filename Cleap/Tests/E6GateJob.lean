import Cleap.Tests.E6GateFixture
import Cleap.Meta.AuditChecks
import Audit.Types

/-!
# Cleap.Tests.E6GateJob: a job that imports a gate and doesn't audit it (step E6.1, T2)

doc/TASK-E6.md T2, Q2: importing isn't checking. This job imports `Cleap.Tests.E6GateFixture`, whose
gate `e6g.countGate` is recorded, and runs the audit of generated declarations and types but not the
gate audit. Its own record holds no gate, so the coverage check run with this job against the
fixture's environment fails, naming the gate (`scripts/test-checks.sh` §7).
-/

/--
info: audit: 48 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 48 none; 195 generated proofs, structural, executable, profiles: 68 none, 127 propext + Quot.sound
-/
#guard_msgs in
#audit_generated

/--
info: type audit: 13 generated types in 13 groups; 92 constructors, 13 recursors, 247 auxiliaries; every constant safe and total (3 constructor indices run by Lean's own tag reader); profiles: 262 none, 103 propext + Quot.sound
---
info: type audit: 10 groups of inductive predicates; 0 of their constants can compute data, 0 at profile none; others: []
-/
#guard_msgs in
#audit_types
