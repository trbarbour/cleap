import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M121Client: a bakery's plan as a public query (step M121)

doc/TASK-LEAN-AFTER-976.md M121; doc/reports/REPORT-M121.md. The graph and the replies come through public commands. The guards are written from the innermost unknown outwards, so that guard `i` is about unknown `i`.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M121Client

/-- Ten days of baking in batches of 12, sold on the same day, with oven time for `time` batches. The result is the number of batches on the last day. -/
@[logic] def bakery : N :=
  let time : N := free
  let b0 : N := free
  let b1 : N := free
  let b2 : N := free
  let b3 : N := free
  let b4 : N := free
  let b5 : N := free
  let b6 : N := free
  let b7 : N := free
  let b8 : N := free
  let b9 : N := free
  atom!(40 ≤ 12 * b9) &>
  atom!(50 ≤ 12 * b8) &>
  atom!(61 ≤ 12 * b7) &>
  atom!(37 ≤ 12 * b6) &>
  atom!(71 ≤ 12 * b5) &>
  atom!(47 ≤ 12 * b4) &>
  atom!(52 ≤ 12 * b3) &>
  atom!(66 ≤ 12 * b2) &>
  atom!(43 ≤ 12 * b1) &>
  atom!(58 ≤ 12 * b0) &>
  atom!(b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 ≤ time) &> b9
#logic_graph bakery public time
#logic_neg_table bakery rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The default run. -/
def runBakery : RunReport bakery.ctx bakery.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M121Client
