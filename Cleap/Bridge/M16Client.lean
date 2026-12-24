import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M16Client: a system that rounding up refutes (step M16)

doc/TASK-LEAN-AFTER-451.md M16. The graph and the reply come through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M16Client

/-- `u + v + a ≤ w` and `w + a ≤ u + v + 1` say `2a ≤ 1`, and the first guard says `1 ≤ 2a`. One half for `a` and for `w` satisfies
all three, so no sum of them refutes the system. In numbers `a` is at least 1, and then the sum of the last two is a contradiction. -/
@[logic] def rounded : N :=
  let a : N := free; let u : N := free; let v : N := free; let w : N := free
  atom!(1 ≤ a + a) &> atom!(u + v + a ≤ w) &> atom!(w + a ≤ u + v + 1) &> a
#logic_graph rounded
#logic_neg_table rounded rules [guardAtom, letFree, guardsClash, freeN]

/-- The default run. -/
def runR : RunReport rounded.ctx rounded.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M16Client
