import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M122Client: a query with an equation, its swapped copy and a repeated guard (step M122)

doc/TASK-LEAN-AFTER-976.md M122. The graph and the table come through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M122Client

/-- Guards 0 and 1 are one equation with its sides swapped, and guards 2 and 3 are the same. Guard 4 is an equation again. -/
@[logic] def twice : N :=
  let p : N := free
  let w : N := free; let u : N := free; let v : N := free
  atom!(w + 2 * u + 2 * v = p) &> atom!(p = w + 2 * u + 2 * v) &> atom!(u ≤ v) &> atom!(u ≤ v) &> atom!(u = w + 1) &> w
#logic_graph twice public p
#logic_neg_table twice rules [guardAtom, letFree, guardsClash, valueClash, freeN]

end Cleap.Bridge.M122Client
