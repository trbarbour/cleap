import Cleap.Bridge.E11DiamondA
import Cleap.Bridge.E11DiamondB

/-!
# Cleap.Bridge.E11DiamondAB: the diamond, `A` imported first (step E11.4, T5, T6)

doc/TASK-E11.md D6, D7. Both sides of the diamond are imported. For `dq` they registered different
readable theorems: the request that would read one is refused as ambiguous, naming both, with the same
message as in `Cleap.Bridge.E11DiamondBA` (the other import order), and is rolled back. For `sq` both
registered the same theorem, `sq_read`: it is used once (T5's same-theorem case). `sq_read`'s right side
is its left side restated (T6, D7): accepted, and its read claim depends on the standard axioms only
(and is audited with every generated claim by `Cleap.Bridge.AuditAll`).
-/

namespace Cleap.Bridge.E11DiamondAB

open Cleap.Bridge.E11DiamondBase

/--
error: logic: `Cleap.Bridge.E11DiamondBase.dq` has 2 different readable theorems, from modules imported together: `Cleap.Bridge.E11DiamondA.dqA` (registered in `Cleap.Bridge.E11DiamondA`), `Cleap.Bridge.E11DiamondB.dqB` (registered in `Cleap.Bridge.E11DiamondB`). A query's readable theorem is one theorem, never chosen by import order (D6 of doc/TASK-E11.md): import one of the registering modules only
-/
#guard_msgs in #logic_graph_sound dq

-- A third registration where both are imported: refused by the same ambiguity.
/--
error: logic: `Cleap.Bridge.E11DiamondBase.dq` has 2 different readable theorems, from modules imported together: `Cleap.Bridge.E11DiamondA.dqA` (registered in `Cleap.Bridge.E11DiamondA`), `Cleap.Bridge.E11DiamondB.dqB` (registered in `Cleap.Bridge.E11DiamondB`). A query's readable theorem is one theorem, never chosen by import order (D6 of doc/TASK-E11.md): import one of the registering modules only
-/
#guard_msgs in
@[logic_graph_read dq] theorem dqC : ∀ (x : Nat) (v : Cleap.Source.Val .nat),
    Cleap.Bridge.Graph.selGraph dq.sel dq.body (Cleap.Source.Val.ofNat x, ()) v ↔
      Cleap.Bridge.Graph.selGraph dq.sel dq.body (Cleap.Source.Val.ofNat x, ()) v := fun _ _ => Iff.rfl

-- Nothing of the refused request remains.
/-- info: false -/
#guard_msgs in
run_meta Lean.logInfo m!"{(← Lean.getEnv).contains `Cleap.Bridge.E11DiamondBase.dq.soundAt}"

/-- info: [Cleap.Bridge.E11DiamondBase.sq_read] -/
#guard_msgs in
run_meta do
  let rs ← Cleap.Bridge.GraphGen.readRecords `Cleap.Bridge.E11DiamondBase.sq
  Lean.logInfo m!"{rs.toList.map (·.thm)}"

/--
info: #logic_graph_sound Cleap.Bridge.E11DiamondBase.sq:
  sq.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  sq.soundAtRead: the same, read through sq_read
-/
#guard_msgs in #logic_graph_sound sq

/-- info: 'Cleap.Bridge.E11DiamondBase.sq.soundAtRead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.E11DiamondBase.sq.soundAtRead

end Cleap.Bridge.E11DiamondAB
