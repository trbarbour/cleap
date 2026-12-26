import Cleap.Meta.AuditChecks
import Audit.Types
import Cleap.Meta.Provider
import Cleap.Bridge.AuditAllImports

/-!
# Cleap.Bridge.AuditAll: one audit of generated code over both families of tests (step E3, C7)

doc/TASK-E3.md C7. Until step E3 the lifted bits were derived twice, so the test tree (`Cleap.Tests`)
and the source bridge's tests (`Cleap.Bridge.ExtractTests`, whose module `Cleap.Bridge.Axioms` ran
its own audit) couldn't be imported together ("environment already contains `Bool.L.recOn`",
REPORT-P7 F8), and the audit of generated code was pinned in two halves. With one owner of the
bits (`Cleap.Std.Bool`, H8) this module imports what `Cleap.Tests.Audit` imports, the bridge's
tests, and steps V5's and V7's clients, and runs the audit (`Cleap.Meta.Audit`, D29) once over all
of it. The two half-pins are retired (REPORT-E3, C5): `Cleap.Tests.Audit` pinned 1061 declarations and
2429 proofs, `Cleap.Bridge.Axioms` 119 and 637. The clients' generated claims are audited here for
the first time; three library lemmas they reach were proved by recursion on `Val .nat`, which Lean
compiles through well-founded recursion, and are now proved by induction on a number (REPORT-E3).

Step E4 (doc/TASK-E4.md H6, H8). The import list was written by hand until integration step I4a
generated it from the inventory, in its own module `Cleap.Bridge.AuditAllImports` (since step I43
written by the build, and not in git); an omission was already detected: `lake exe coverage` loads every module of the inventory that is not a fixture, collects the
generated names each contributes, and fails, naming each, on any this job doesn't visit. When E4
started it found 681 generated declarations and 2830 generated proofs, in 55 modules, that no audit had
ever visited; all pass. This module contributes no generated name of its own, and the audit is its
last command, so what it audits is exactly what it loads. Until 20 December the pin was global: a
change that added generated code re-pinned it, on a base that had every other such change
(REPORT-E4), and every merge of `main` into a branch had to re-pin by hand. Since integration rule I1
(doc/CHECKS.md "Integration rules") this job pins verdicts only (`cleap.audit.totals false`); its
totals are printed by `lake exe coverage`, and per-module counts are to be pinned per contribution
(step I2).
-/

/--
info: audit: every generated declaration structural, axiom-free up to tier 2 callees; every generated proof structural, executable; every profile within policy
-/
#guard_msgs in
-- The budget (H8): one job, at most 5 minutes of CI time. The heartbeat limit enforces it
-- deterministically: on 19 December the audit needed between 400000 and 600000 (47 s locally,
-- after check 1's memo; 989 s in CI before it, under the old limit 20000000, which nothing
-- noticed). 1500000 leaves room for growth and fails well before 5 minutes of CI; a PR that hits
-- it should look for the cost (or split the job, E5.5), not raise the limit.
set_option cleap.audit.totals false in
set_option maxHeartbeats 1500000 in
#audit_generated

/-! ## Generated types (step E6.2, doc/TASK-E6.md Q3)

Every inductive type a generator recorded in `generatedTypeExt`: its mutual group, constructors,
recursors and Lean's auxiliaries (by the rule of step E5), every constant safe and total, with their axioms
(`Audit/Types.lean`). Verdicts only, as above (rule I1); a constant of a predicate group that can
compute data and is not at profile `none` is an error. -/

/--
info: type audit: every generated type's constants safe and total, profiles within policy; every constant of an inductive predicate group that can compute data is at profile none
-/
#guard_msgs in
set_option cleap.audit.totals false in
#audit_types

/-! ## One provider per derived lemma (step E13.2, doc/TASK-E13.md S3)

A derived lemma with a registered provider (`#logic_provider`) is derived by its provider only: no other
module of the tree declares and records it again. Verdict only. -/

/-- info: provider check: each provided name is derived by its provider only -/
#guard_msgs in
#provider_check

/-! ## Constants of public statements (step E10.5, doc/TASK-E10.md A8)

No generated statement reaches a library constant under a test's name, nor does a library module's
generated statement reach a test constant. There is no allowance since step E11.3 (`Audit/Types.lean`).
The verdict is pinned (integration rule I1). -/

/--
info: public constants: every generated statement walked; none reaches a constant in a test namespace
-/
#guard_msgs in
set_option cleap.audit.totals false in
#audit_public_consts
