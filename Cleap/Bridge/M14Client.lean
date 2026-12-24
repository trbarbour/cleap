import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M14Client: a query that two rules refute (step M14)

doc/TASK-LEAN-AFTER-451.md, M14. The graph and the table come through public commands. The other clients of the step are `round3` and
`control` of `M13Client`, and `gapSum` of `M12Client`.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M14Client

/-- `1 ≤ a`, `a ≤ b`, `b ≤ 0`: all three are needed, so no pair of them refutes it. Raising does, and so does the sum of the three. The
table asks for the sum first. -/
@[logic] def both : N :=
  let a : N := free; let b : N := free
  atom!(1 ≤ a) &> atom!(a ≤ b) &> atom!(b ≤ 0) &> Cleap.Std.add a b
#logic_graph both
#logic_neg_table both rules [freeN, guardAtom, letFree, guardsClash]

end Cleap.Bridge.M14Client
