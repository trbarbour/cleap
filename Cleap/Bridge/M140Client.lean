import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M140Client: a query whose result excludes a value by itself (step M140)

doc/TASK-LEAN-AFTER-1033.md M140. The graph and the table come through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M140Client

/-- A number from 1 to 10. That 0 is none comes from no guard: `u + 1 = 0` has no solution. -/
@[logic] def above : N :=
  let u : N := free
  atom!(u ≤ 9) &> N.succ u
#logic_graph above
#logic_neg_table above rules [guardAtom, letFree, guardsClash, valueClash, freeN]

end Cleap.Bridge.M140Client
