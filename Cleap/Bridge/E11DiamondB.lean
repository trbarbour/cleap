import Cleap.Bridge.E11DiamondBase

/-!
# Cleap.Bridge.E11DiamondB: the other side of the diamond (step E11.4, T5)

doc/TASK-E11.md D6. Registers `dqB` as the readable theorem of `dq`, and `sq_read` for `sq`. Alone, both
registrations stand.
-/

namespace Cleap.Bridge.E11DiamondB

open Cleap.Bridge.Graph Cleap.Bridge.E11DiamondBase
open Cleap.Source (Val)

/-- This side's readable theorem of `dq`, a different one: the graph, with `True` beside it. -/
@[logic_graph_read dq] theorem dqB : ∀ (x : Nat) (v : Val .nat),
    selGraph dq.sel dq.body (Val.ofNat x, ()) v ↔ (selGraph dq.sel dq.body (Val.ofNat x, ()) v ∧ True) :=
  fun _ _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

attribute [logic_graph_read sq] sq_read

/-- info: [(Cleap.Bridge.E11DiamondB.dqB, Cleap.Bridge.E11DiamondB)] -/
#guard_msgs in
run_meta do
  let rs ← Cleap.Bridge.GraphGen.readRecords `Cleap.Bridge.E11DiamondBase.dq
  Lean.logInfo m!"{rs.toList.map fun r => (r.thm, r.module)}"

end Cleap.Bridge.E11DiamondB
