import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M15Client: requests for one value that a sum with the value's equation refutes (step M15)

doc/TASK-LEAN-AFTER-451.md M15.2. The graphs and the replies come through public commands. `pinned` of `M13Client` is the first
client of the step; these change its guard, its environment, its table and its result.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M15Client

/-- `pinned` with another constant in the second guard: `2a ≤ 2`, so 0 and 1. -/
@[logic] def pinned2 : N :=
  let a : N := free; let u : N := free; let v : N := free; let w : N := free
  atom!(u + v + a ≤ w) &> atom!(w + a ≤ u + v + 2) &> a
#logic_graph pinned2
#logic_neg_table pinned2 rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- `pinned` with that constant public: `2a ≤ k`. -/
@[logic] def pinnedBy : N :=
  let k : N := free
  let a : N := free; let u : N := free; let v : N := free; let w : N := free
  atom!(u + v + a ≤ w) &> atom!(w + a ≤ u + v + k) &> a
#logic_graph pinnedBy public k
#logic_neg_table pinnedBy rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- `pinned` with a first guard `a ≤ 3`, which the table refutes by itself for a larger value. -/
@[logic] def pinnedCap : N :=
  let a : N := free; let u : N := free; let v : N := free; let w : N := free
  atom!(a ≤ 3) &> atom!(u + v + a ≤ w) &> atom!(w + a ≤ u + v + 1) &> a
#logic_graph pinnedCap
#logic_neg_table pinnedCap rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- `pinned` without `valueClash` in its table. -/
@[logic] def pinnedOff : N :=
  let a : N := free; let u : N := free; let v : N := free; let w : N := free
  atom!(u + v + a ≤ w) &> atom!(w + a ≤ u + v + 1) &> a
#logic_graph pinnedOff
#logic_neg_table pinnedOff rules [guardAtom, letFree, guardsClash, freeN]

/-- The guards of `pinned` with `a + b` for `a`, and that sum as the result: two private numbers, so the equation isn't read. -/
@[logic] def pinnedSum : N :=
  let a : N := free; let b : N := free; let u : N := free; let v : N := free; let w : N := free
  atom!(u + v + a + b ≤ w) &> atom!(w + a + b ≤ u + v + 1) &> Cleap.Std.add a b
#logic_graph pinnedSum
#logic_neg_table pinnedSum rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- `u + a ≤ w ≤ u`: only `a = 0`. No guard pushes up two unknowns, so the table's search is exact. -/
@[logic] def chased : N :=
  let a : N := free; let u : N := free; let w : N := free
  atom!(u + a ≤ w) &> atom!(w ≤ u) &> a
#logic_graph chased
#logic_neg_table chased rules [guardAtom, letFree, guardsClash, valueClash]

/-- The default run of each query. -/
def run2 : RunReport pinned2.ctx pinned2.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runK : RunReport pinnedBy.ctx pinnedBy.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runX : RunReport pinnedCap.ctx pinnedCap.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runO : RunReport pinnedOff.ctx pinnedOff.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS : RunReport pinnedSum.ctx pinnedSum.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runCh : RunReport chased.ctx chased.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M15Client
