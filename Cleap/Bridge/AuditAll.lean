import Cleap.Meta.Audit
import Audit.Types
import Cleap.Tests.Sharing
import Cleap.Tests.Surface
import Cleap.Tests.Q16
import Cleap.Tests.Names
import Cleap.Tests.Shapes
import Cleap.Tests.RegressTypes
import Cleap.Tests.RegressFuns
import Cleap.Tests.RegressCore
import Cleap.Tests.Review
import Cleap.Tests.Boundaries
import Cleap.Tests.Admissible
import Cleap.Tests.Connect
import Cleap.Tests.Constraints
import Cleap.Tests.Evidence
import Cleap.Tests.Correspondence
import Cleap.Tests.Milestone
import Cleap.Tests.SearchDiff
import Cleap.Tests.Rigid
import Cleap.Tests.Witness
import Cleap.Tests.Combinations
import Cleap.Tests.Precondition
import Cleap.Tests.RigidInstances
import Cleap.Tests.Grounding
import Cleap.Tests.Fairness
import Cleap.Tests.Cost
import Cleap.Tests.Solver
import Cleap.Tests.Exhibits
import Cleap.Tests.Constrained
import Cleap.Tests.Capability
import Cleap.Tests.ExactStore
import Cleap.Tests.Capsule
import Cleap.Tests.CapsuleCount
import Cleap.Tests.AtomSurface
import Cleap.Bridge.ExtractTests
import Cleap.Bridge.Capability
import Cleap.Bridge.V5Client
import Cleap.Bridge.V7Client
-- Step E4 (doc/TASK-E4.md E4.3): the modules with generated names that the job had missed,
-- found by `lake exe coverage` (REPORT-E4, first finding).
import Cleap.Bridge.AtomPaired
import Cleap.Bridge.AtomPairedGen
import Cleap.Bridge.B4Tests
import Cleap.Bridge.B5Tests
import Cleap.Bridge.B6ConflictA
import Cleap.Bridge.B6ConflictBase
import Cleap.Bridge.B6Tests
import Cleap.Bridge.B6View
import Cleap.Bridge.B7Base
import Cleap.Bridge.B7Names
import Cleap.Bridge.B7NamesOne
import Cleap.Bridge.CallReading
import Cleap.Bridge.CapabilityRecordTests
import Cleap.Bridge.CaseRecGen
import Cleap.Bridge.CaseRecTests
import Cleap.Bridge.CheckedPaired
import Cleap.Bridge.ClaimsTests
import Cleap.Bridge.ClaimsTypingTests
import Cleap.Bridge.E3CompanyV5
import Cleap.Bridge.E3CompanyV7
import Cleap.Bridge.E5Registration
import Cleap.Bridge.ExtractRecTests
import Cleap.Bridge.G1Mutant
import Cleap.Bridge.G1Query
import Cleap.Bridge.G2Query
import Cleap.Bridge.G3Query
import Cleap.Bridge.G4Query
import Cleap.Bridge.R1Tests
import Cleap.Bridge.R2Tests
import Cleap.Bridge.M1Tests
import Cleap.Bridge.G5Query
import Cleap.Bridge.G5Pair
import Cleap.Bridge.G6Tests
import Cleap.Bridge.U1Tests
import Cleap.Bridge.E10Tests
import Cleap.Bridge.U2Tests
import Cleap.Bridge.G6Mixed
import Cleap.Bridge.G6T2
import Cleap.Bridge.G6OrderA
import Cleap.Bridge.G6OrderB
import Cleap.Bridge.G7Client
import Cleap.Bridge.G7Regressions
import Cleap.Bridge.G7Tests
import Cleap.Bridge.G8Client
import Cleap.Bridge.G8Privs
import Cleap.Bridge.G8Tests
import Cleap.Bridge.NEG3Complement
import Cleap.Bridge.NEG4Tests
import Cleap.Bridge.GuardSupp
import Cleap.Bridge.KxChoice
import Cleap.Bridge.LetFuelCall
import Cleap.Bridge.OpenPaired
import Cleap.Bridge.P10Tests
import Cleap.Bridge.B8Client
import Cleap.Bridge.V11Tests
import Cleap.Bridge.V14Tests
import Cleap.Bridge.FirstPage
import Cleap.Bridge.B8Refusals
import Cleap.Bridge.P11Alias
import Cleap.Bridge.P12Tests
import Cleap.Bridge.P15Tests
import Cleap.Bridge.P16Tests
import Cleap.Bridge.P11Client
import Cleap.Bridge.P11Mutants
import Cleap.Bridge.P11Query
import Cleap.Bridge.P11Surface
import Cleap.Bridge.PairGenReg
import Cleap.Bridge.PairGenTests
import Cleap.Bridge.PairIterates
import Cleap.Bridge.PairRecGen
import Cleap.Bridge.PairSourceGen
import Cleap.Bridge.PairSourceNest
import Cleap.Bridge.PairTypingTests
import Cleap.Bridge.PairUnifyGen
import Cleap.Bridge.ProdLegA
import Cleap.Bridge.ProdLegB
import Cleap.Bridge.ReadingDiagnosticsTests
import Cleap.Bridge.ReadingTests
import Cleap.Bridge.S10Surface
import Cleap.Bridge.S5Call5
import Cleap.Bridge.S5Guard
import Cleap.Bridge.SumChoice
import Cleap.Bridge.SumToOpen
import Cleap.Bridge.T6Joint
import Cleap.Bridge.TypingSourceTests
import Cleap.Bridge.PairEnvGenTests
import Cleap.Bridge.PairEnvGuardTests
import Cleap.Bridge.V10Tests
import Cleap.Bridge.V2Regressions
import Cleap.Bridge.V5Emission
import Cleap.Bridge.V7Tests
import Cleap.Tests.AltBound
import Cleap.Tests.EmptyLog
import Cleap.Tests.Operators
import Cleap.Tests.RunGenerated
import Cleap.Tests.S5Evidence
import Cleap.Tests.S5Keys
import Cleap.Tests.S5Legal
import Cleap.Tests.SortedAnswers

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

Step E4 (doc/TASK-E4.md H6, H8). The import list is still written by hand, but an omission is now
detected: `lake exe coverage` loads every module of the inventory that is not a fixture, collects the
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

/-! ## Constants of public statements (step E10.5, doc/TASK-E10.md A8)

No generated statement reaches a library constant under a test's name, nor does a library module's
generated statement reach a test constant, outside the named allowance (`Audit/Types.lean`). The
verdict is pinned (integration rule I1). -/

/--
info: public constants: every generated statement walked; none reaches a constant in a test namespace outside the allowance, and every allowance entry is used
-/
#guard_msgs in
set_option cleap.audit.totals false in
#audit_public_consts
