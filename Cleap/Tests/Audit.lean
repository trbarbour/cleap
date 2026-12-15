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

/-!
# The audit of every generated lifted declaration (TASK-3y, Rules and acceptance criteria)

Imports every test module that generates declarations, and checks all of them: each is a plain
definition, structural (no well-founded recursion reached through the package) and axiom-free
(`Cleap.Meta.Audit`). Generated theorems and bundles (the connections of step 3i, J1) are
checked by rule P: structural, with no axiom beyond the permitted three (TASK-3i J7). The counts
are pinned, so that a generator that stops recording its output
is noticed.
-/

/-- info: audit: 509 generated declarations, structural and axiom-free; 289 generated proofs, structural with permitted axioms -/
#guard_msgs in
#audit_generated
