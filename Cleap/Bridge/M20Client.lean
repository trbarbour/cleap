import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M20Client: queries whose result is a sum (step M20)

doc/TASK-LEAN-PARALLEL-478.md M20.3. The graphs and the replies come through public commands. `pinnedSum` of `M15Client` is the first client of the
step; these use an unknown twice, add three numbers, and add a public input.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M20Client

/-- `a + u ≤ w ≤ u + 1`, so `a ≤ 1`. The result is `a + a`: 0 or 2. -/
@[logic] def twice : N :=
  let a : N := free; let u : N := free; let w : N := free
  atom!(a + u ≤ w) &> atom!(w ≤ u + 1) &> Cleap.Std.add a a
#logic_graph twice
#logic_neg_table twice rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- `a + b + 1 ≤ c`, with the result `(a + b) + c`: 1 or more. The inner sum is a `let` of its own in the source term. -/
@[logic] def three : N :=
  let a : N := free; let b : N := free; let c : N := free
  atom!(a + b + 1 ≤ c) &> Cleap.Std.add (Cleap.Std.add a b) c
#logic_graph three
#logic_neg_table three rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- `a ≤ 3`, with the result `a + k` for a public `k`: from `k` to `k + 3`. -/
@[logic] def shifted : N :=
  let k : N := free; let a : N := free
  atom!(a ≤ 3) &> Cleap.Std.add a k
#logic_graph shifted public k
#logic_neg_table shifted rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The default run of each query. -/
def runT : RunReport twice.ctx twice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def run3 : RunReport three.ctx three.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS : RunReport shifted.ctx shifted.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M20Client
