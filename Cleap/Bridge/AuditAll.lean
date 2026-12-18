import Cleap.Meta.Audit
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
-/

/--
info: audit: 1189 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 1188 none, 1 propext + Quot.sound; 3157 generated proofs, structural, executable, profiles: 1018 none, 2139 propext + Quot.sound
-/
#guard_msgs in
#audit_generated
