import Cleap.Meta.AuditChecks
import Cleap.Bridge.AuditAllImports

/-!
# Cleap.Bridge.AuditEqual: the audit's memos against their reference walks, on a sample

Checks 1 and 2 of `#audit_generated` (`Cleap.Bridge.AuditAll`) read each constant's result from a
memo shared by every root of a run (`structuralViolationsM`, `check2Set`); the reference walks
(`structuralViolations`, `check2Axioms`) walk each root's closure afresh. Over every recorded root
the comparison took 31 minutes (check 1) and 9 minutes (check 2) locally on 20 December, both equal
in both orders (doc/trace/AUDIT3.md), which is too slow for every PR's CI. Fable's ruling of
20 December: CI runs a deterministic sample of the roots sorted by name, in both orders, under a
fixed heartbeat budget each: check 1 on one root in 50 (about 88,000 on 20 December, after A4), check 2
on one root in 100 (its reference costs more per root; about 110,000). The full comparison
is recorded in the trace, and any PR that changes `marksWalk`, `ScopeMemo` or check 1's walk runs it
again until a separate workflow does.

It doesn't wait for the audit (step I19.2, K2): it imports what the job imports and not the job, whose verdict it
doesn't use. Its roots are the job's, name by name and in order, since the job's own module records none (`lake exe
coverage` fails if it does). It stands above the audit's subjects, with its reason in `Audit.Inventory.aboveAudit`.
-/

/-- info: audit check 1: the shared memo equals the reference on one recorded root in 51 in both orders -/
#guard_msgs in
set_option maxHeartbeats 200000 in
#audit_struct_equal_every 50

/-- info: audit check 2: the shared memo equals the reference on one recorded root in 100 in both orders -/
#guard_msgs in
set_option maxHeartbeats 250000 in
#audit_check2_equal_every 100
