import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M148Client: shifts of two hours, and a delay that cancels (step M148)

doc/TASK-LEAN-AFTER-1147.md M148. The graphs and the tables come through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M148Client

/-- How many shifts? Each is two hours and costs 5. Half a shift can't be had, so 7 hours cost 20. -/
@[logic] def shifts : N :=
  let need : N := free; let budget : N := free
  let s : N := free
  atom!(need ≤ 2 * s) &> atom!(5 * s ≤ budget) &> s
#logic_graph shifts public need budget
#logic_neg_table shifts rules [guardAtom, letFree, guardsClash, freeN]

/-- When to start? The work ends `late` hours later than planned, whatever that is, not before `ready` and not after `close`. -/
@[logic] def start : N :=
  let ready : N := free; let late : N := free; let close : N := free
  let s : N := free
  atom!(ready ≤ s + late) &> atom!(s + late ≤ close) &> s
#logic_graph start public ready late close
#logic_neg_table start rules [guardAtom, letFree, guardsClash, freeN]

end Cleap.Bridge.M148Client
