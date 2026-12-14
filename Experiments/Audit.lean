import Experiments.Meta.Audit
import Experiments.X3.Types
import Experiments.X4.Skeletons
import Experiments.X4.Core

/-!
# The audit of every generated lifted declaration (TASK-3x, acceptance criterion 3)

Imports every module that generates declarations, and checks all of them (see
`Experiments.Meta.Audit`). The count is pinned, so that a generator that stops recording its
output is noticed.
-/

/-- info: audit: 150 generated declarations, structural and axiom-free -/
#guard_msgs in
#audit_generated
