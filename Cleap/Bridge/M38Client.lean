import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M38Client: step M30's example as a query of the public commands (step M38)

doc/TASK-LEAN-AFTER-625.md M38. The graphs and the replies come through public commands. `oddRest` of step M23 is the query for a requested value.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M38Client

/-- The generated system `E:669`, whose guards refute each other only with rounding: `a + 2c ≤ 2b + 3` says `c ≤ b + 1`, and `a + 2b + 3 ≤ 2c` says `b + 2 ≤ c`. -/
@[logic] def tight : N :=
  let c : N := free; let b : N := free; let a : N := free
  atom!(2 ≤ c) &> atom!(a + a ≤ b + 3) &> atom!(a + c + c ≤ b + b + 3) &> atom!(a + b + b + 3 ≤ c + c) &> atom!(c ≤ a + a + b + b) &> a
#logic_graph tight
#logic_neg_table tight rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The same with 4 in the third guard. It has results. -/
@[logic] def loose : N :=
  let c : N := free; let b : N := free; let a : N := free
  atom!(2 ≤ c) &> atom!(a + a ≤ b + 3) &> atom!(a + c + c ≤ b + b + 4) &> atom!(a + b + b + 3 ≤ c + c) &> atom!(c ≤ a + a + b + b) &> a
#logic_graph loose
#logic_neg_table loose rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- `w + 2u + 2v = k` for a public `k`: `oddRest` of step M23 is this at 7. So `w` is odd exactly where `k` is. -/
@[logic] def restOf : N :=
  let k : N := free
  let w : N := free; let u : N := free; let v : N := free
  atom!(w + u + u + v + v ≤ k) &> atom!(k ≤ w + u + u + v + v) &> w
#logic_graph restOf public k
#logic_neg_table restOf rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The default run of each query. -/
def runT : RunReport tight.ctx tight.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runL : RunReport loose.ctx loose.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runR : RunReport restOf.ctx restOf.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M38Client
