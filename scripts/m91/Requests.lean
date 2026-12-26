import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# The client of step M91, private to this directory

Two private numbers, so that the command finds them by step M7's search. `lo` is read by a guard. No guard reads `z`.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace M91

/-- `lo ≤ a ≤ b`, and `a + b` is the result. The least one is `2 lo`. -/
@[logic] def sum : N :=
  let lo : N := free; let z : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> Cleap.Std.add a b
#logic_graph sum public lo z
#logic_neg_table sum rules [guardAtom, letFree, guardsClash]
def sum.run : RunReport sum.ctx sum.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end M91
