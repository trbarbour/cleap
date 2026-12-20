import Cleap.Bridge.E11DiamondB
import Cleap.Bridge.E11DiamondA

/-!
# Cleap.Bridge.E11DiamondBA: the diamond, `B` imported first (step E11.4, T5, T6)

doc/TASK-E11.md D6, D7. Both sides of the diamond are imported. For `dq` they registered different
readable theorems: the request that would read one is refused as ambiguous, naming both, with the same
message as in `Cleap.Bridge.E11DiamondAB` (the other import order), and is rolled back. For `sq` both
registered the same theorem, `sq_read`: it is used once (T5's same-theorem case). `sq_read`'s right side
is its left side restated (T6, D7): accepted, and its read claim depends on the standard axioms only
(and is audited with every generated claim by `Cleap.Bridge.AuditAll`).
-/

namespace Cleap.Bridge.E11DiamondBA

open Cleap.Bridge.E11DiamondBase

/--
error: logic: `Cleap.Bridge.E11DiamondBase.dq` has 2 different readable theorems, from modules imported together: `Cleap.Bridge.E11DiamondA.dqA` (registered in `Cleap.Bridge.E11DiamondA`), `Cleap.Bridge.E11DiamondB.dqB` (registered in `Cleap.Bridge.E11DiamondB`). A query's readable theorem is one theorem, never chosen by import order (D6 of doc/TASK-E11.md): import one of the registering modules only
-/
#guard_msgs in #logic_graph_sound dq

-- Nothing of the refused request remains.
/-- info: false -/
#guard_msgs in
run_meta Lean.logInfo m!"{(← Lean.getEnv).contains `Cleap.Bridge.E11DiamondBase.dq.soundAt}"

-- The same-theorem case, in this order too: one theorem. (Its request runs in
-- `Cleap.Bridge.E11DiamondAB` only: both modules are in one audit job, which can hold `sq.soundAt` once.)
/-- info: [Cleap.Bridge.E11DiamondBase.sq_read] -/
#guard_msgs in
run_meta do
  let rs ← Cleap.Bridge.GraphGen.readRecords `Cleap.Bridge.E11DiamondBase.sq
  Lean.logInfo m!"{rs.toList.map (·.thm)}"

end Cleap.Bridge.E11DiamondBA
