import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M12Client: a system whose first case takes all the turns, and two that a sum of guards refutes (step M12)

doc/TASK-M12.md T2, T4 and M12.3. The graph and the replies come through public commands. The other client of the step is `three` of
`M11Client`.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M12Client

/-- `1 ≤ a + b`, `h ≤ c + d`, `h ≤ e + f`, `e + f + a ≤ h`: a result only with `a = 0`. The search begins with `a = 1`,
and there each way to share out `c + d` is tried with each way to share out `e + f`. -/
@[logic] def crowded : N :=
  let h : N := free
  let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  atom!(1 ≤ a + b) &> atom!(h ≤ c + d) &> atom!(h ≤ e + f) &> atom!(e + f + a ≤ h) &> Cleap.Std.add a b
#logic_graph crowded public h
#logic_neg_table crowded rules [guardAtom, letFree, guardsClash]

/-- `a + b + 9 ≤ c` and `c + d + 9 ≤ a + b`: no result, since together they say `d + 18 ≤ 0`. The cases have no end, and
only the rule `freeN` adds guards up. -/
@[logic] def gap : N :=
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(a + b + 9 ≤ c) &> atom!(c + d + 9 ≤ a + b) &> Cleap.Std.add a b
#logic_graph gap
#logic_neg_table gap rules [guardAtom, letFree, guardsClash]

/-- The same with `freeN` in the table. -/
@[logic] def gapSum : N :=
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(a + b + 9 ≤ c) &> atom!(c + d + 9 ≤ a + b) &> Cleap.Std.add a b
#logic_graph gapSum
#logic_neg_table gapSum rules [guardAtom, letFree, guardsClash, freeN]

/-- The default run of each query. -/
def runC : RunReport crowded.ctx crowded.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runG : RunReport gap.ctx gap.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS : RunReport gapSum.ctx gapSum.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M12Client
