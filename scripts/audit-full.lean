import Cleap.Meta.AuditChecks
import Cleap.Bridge.AuditAllImports

/-!
# The audit's memos against their reference walks, on every root (CM1 in doc/CHECKS.md)

Checks 1 and 2 of `#audit_generated` (`Cleap.Bridge.AuditAll`) share one memo across roots
(`structuralViolationsM`, `check2Set`). The reference walks (`structuralViolations`,
`check2Axioms`) visit each root on its own. CI compares the two on fixtures (`AuditSelfTest`,
`AuditCycle`) and on a sample; this file compares them on every recorded generated declaration
and proof that the audit job loads, in both orders. It is too slow for each pull request
(31 and 9 minutes locally on 20 December), so `.github/workflows/audit-full.yml` runs it by hand
and weekly. Not a module of the library: run as `lake env lean scripts/audit-full.lean` after
`lake build Cleap.Bridge.AuditAllImports`. It prints counts; nothing pins them (integration rule I1).
-/

set_option maxHeartbeats 0 in
#audit_struct_equal

set_option maxHeartbeats 0 in
#audit_check2_equal
