import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M108Client: requests with guards that a contradiction doesn't need (step M108)

doc/TASK-LEAN-AFTER-928.md M108. The graphs and the replies come through public commands. Guards are counted from 0.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M108Client

/-- Guards 1 and 2 contradict each other, and so do 1 and 3, which says the same as 2. Guard 4 is false by itself. Guard 0 is an equation, so it has two rows, and is at fault for nothing. -/
@[logic] def crowd : N :=
  let t : N := free; let b : N := free; let a : N := free
  atom!(a + b = t + 4) &> atom!(2 * a + 1 ≤ 2 * b) &> atom!(b ≤ a) &> atom!(b ≤ a) &> atom!(t + 5 ≤ 3) &> a
#logic_graph crowd
#logic_neg_table crowd rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- `w` is even, by guard 1. The others say other things. -/
@[logic] def even : N :=
  let w : N := free; let u : N := free
  atom!(w + u = 12) &> atom!(w = 2 * u) &> atom!(u ≤ 9) &> w
#logic_graph even
#logic_neg_table even rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The default run of each query. -/
def runCrowd : RunReport crowd.ctx crowd.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runEven : RunReport even.ctx even.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M108Client
