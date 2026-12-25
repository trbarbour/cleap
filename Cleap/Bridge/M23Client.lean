import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M23Client: a query whose results are odd (step M23)

doc/TASK-LEAN-PARALLEL-501.md M23. The graph and the replies come through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M23Client

/-- `w + 2u + 2v = 7`, as two guards: `w` is 1, 3, 5 or 7. At an even value the guards ask that `2(u + v)` is odd, which fractions allow. -/
@[logic] def oddRest : N :=
  let w : N := free; let u : N := free; let v : N := free
  atom!(w + u + u + v + v ≤ 7) &> atom!(7 ≤ w + u + u + v + v) &> w
#logic_graph oddRest
#logic_neg_table oddRest rules [guardAtom, letFree, guardsClash, valueClash, freeN]

end Cleap.Bridge.M23Client
