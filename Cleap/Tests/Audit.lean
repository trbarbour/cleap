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

/-!
# The audit of every generated lifted declaration (TASK-3y, Rules and acceptance criteria)

Imports every test module that generates declarations, and checks all of them: each is a plain
definition, structural (no well-founded recursion reached through the package) and axiom-free
(`Cleap.Meta.Audit`). The count is pinned, so that a generator that stops recording its output
is noticed.
-/

/-- info: audit: 328 generated declarations, structural and axiom-free -/
#guard_msgs in
#audit_generated
