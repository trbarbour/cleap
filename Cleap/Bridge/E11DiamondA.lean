import Cleap.Bridge.E11DiamondBase

/-!
# Cleap.Bridge.E11DiamondA: one side of the diamond (step E11.4, T5)

doc/TASK-E11.md D6. Registers `dqA` as the readable theorem of `dq`, and `sq_read` for `sq`. Alone, both
registrations stand.
-/

namespace Cleap.Bridge.E11DiamondA

open Cleap.Bridge.Graph Cleap.Bridge.E11DiamondBase
open Cleap.Source (Val)

/-- This side's readable theorem of `dq`: the graph, restated. -/
@[logic_graph_read dq] theorem dqA : ∀ (x : Nat) (v : Val .nat),
    selGraph dq.sel dq.body (Val.ofNat x, ()) v ↔ selGraph dq.sel dq.body (Val.ofNat x, ()) v :=
  fun _ _ => Iff.rfl

attribute [logic_graph_read sq] sq_read

/-- info: [(Cleap.Bridge.E11DiamondA.dqA, Cleap.Bridge.E11DiamondA)] -/
#guard_msgs in
run_meta do
  let rs ← Cleap.Bridge.GraphGen.readRecords `Cleap.Bridge.E11DiamondBase.dq
  Lean.logInfo m!"{rs.toList.map fun r => (r.thm, r.module)}"

end Cleap.Bridge.E11DiamondA
