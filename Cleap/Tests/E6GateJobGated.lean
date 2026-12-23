import Cleap.Tests.E6GateFixture
import Cleap.Meta.AuditChecks
import Audit.Types

/-!
# Cleap.Tests.E6GateJobGated: the same job with the gate audit (step E6.1, T2's control)

doc/TASK-E6.md T2. As `Cleap.Tests.E6GateJob`, and it also runs `#count_gate_audit`, so the coverage
check against `Cleap.Tests.E6GateFixture`'s environment passes (`scripts/test-checks.sh` §7).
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

/-- info: count gate audit: 1 gates declared by `count_gate`; made without it: [] -/
#guard_msgs in
#count_gate_audit
