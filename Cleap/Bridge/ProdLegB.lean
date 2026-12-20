import Cleap.Tests.Basic
open Cleap.Std (N)

/-!
# Cleap.Bridge.ProdLegB: the other leg of the product diamond (step P2.1, O3, H2)

doc/TASK-P2.md. A downstream module that uses pairs of Peano numbers. It imports the owner of
the product lift (`Cleap.Std.Prod`) through `Cleap.Tests.Basic`, which before step P2.1 derived
`Prod.L` itself: that copy and `Cleap.Bridge.Target`'s could not be imported together (P2.0).
-/

namespace Cleap.Bridge.ProdLegB

open KicsLean Cleap.Tests

/-- The second field of a pair of numerals. -/
@[logic] def secondB : N := match (N.zero, N.succ N.zero) with | (_, b) => b

/--
info: secondB: typed: secondB.typed; conserving: secondB.wellTyped_iff_raw
-/
#guard_msgs in #logic_typing secondB

end Cleap.Bridge.ProdLegB
