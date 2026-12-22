import Cleap.Bridge.GraphGenPair

/-!
# Cleap.Bridge.E11DiamondBase: two queries whose readable theorems are registered downstream (step E11.4)

doc/TASK-E11.md D6, D7, T5, T6. Two queries with a graph and no generated readable theorem (a
local binding of a guarded term: outside the readable fragment; until step G13 a result by choice), and one theorem of the right shape for the second,
registered by nobody here. `Cleap.Bridge.E11DiamondA` and `Cleap.Bridge.E11DiamondB` each register a
different readable theorem for `dq`, and both register `sq_read` for `sq`; `Cleap.Bridge.E11DiamondAB`
and `Cleap.Bridge.E11DiamondBA` import the two in either order.
-/

namespace Cleap.Bridge.E11DiamondBase

open Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Std (N)

/-- The query of the diamond: two modules register different readable theorems for it. -/
@[logic] def dq : N := let x : N := free; let w : N := free; let z : N := free;
  let r : N := (atom!(z = w) &> w); atom!(w = x) &> r

#guard_msgs (drop info) in #logic_graph dq public x

/-- The query of the same-theorem case: two modules register one theorem for it. -/
@[logic] def sq : N := let x : N := free; let w : N := free; let z : N := free;
  let r : N := (atom!(z = w) &> z); atom!(w = x) &> r

#guard_msgs (drop info) in #logic_graph sq public x

/-- **T6** (D7): a readable theorem whose right side is its left side restated. Registration
authorises a proved equivalence of the right shape; it doesn't promise that the right side is simpler
or decidable. Registered downstream, twice. -/
theorem sq_read : ∀ (x : Nat) (v : Val .nat),
    selGraph sq.sel sq.body (Val.ofNat x, ()) v ↔ selGraph sq.sel sq.body (Val.ofNat x, ()) v :=
  fun _ _ => Iff.rfl

end Cleap.Bridge.E11DiamondBase
