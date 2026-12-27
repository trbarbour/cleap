import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M98Client: requests whose contradiction is found after an elimination (step M98)

doc/TASK-LEAN-AFTER-867.md M98. The graphs and the replies come through public commands. `oddRest` of step M23 is the query for a requested value.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M98Client

/-- Boxes of 2,000 pieces: `t` boxes hold `2000 · (a + b) + k` pieces or more, and at most `2000 · (a + b) + 1999`. The second says `t ≤ a + b`, as `t` is a whole number. So there is a
result exactly where `k` is 0. The first guard, `p ≤ t`, is never at fault. -/
@[logic] def boxes : N :=
  let p : N := free; let k : N := free
  let t : N := free; let b : N := free; let a : N := free
  atom!(p ≤ t) &> atom!(2000 * a + 2000 * b + k ≤ 2000 * t) &> atom!(2000 * t ≤ 2000 * a + 2000 * b + 1999) &> a
#logic_graph boxes public p k
#logic_neg_table boxes rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The same term, with a table that has neither `guardsClash` nor `valueClash`. -/
@[logic] def boxesBare : N :=
  let p : N := free; let k : N := free
  let t : N := free; let b : N := free; let a : N := free
  atom!(p ≤ t) &> atom!(2000 * a + 2000 * b + k ≤ 2000 * t) &> atom!(2000 * t ≤ 2000 * a + 2000 * b + 1999) &> a
#logic_graph boxesBare public p k
#logic_neg_table boxesBare rules [guardAtom, letFree, freeN]

/-- Step M23's `oddRest` with an equation for its two guards: `w` is odd. -/
@[logic] def oddSame : N :=
  let w : N := free; let u : N := free; let v : N := free
  atom!(w + 2 * u + 2 * v = 7) &> w
#logic_graph oddSame
#logic_neg_table oddSame rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The default run of each query. -/
def runBoxes : RunReport boxes.ctx boxes.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runBare : RunReport boxesBare.ctx boxesBare.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runSame : RunReport oddSame.ctx oddSame.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M98Client
