import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M19Client: two proofs in either order, and an equation (step M19)

doc/TASK-LEAN-AFTER-476.md, M19. The other clients of the step are those of M12 to M15.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M19Client

/-- `1 ≤ a` and `a ≤ 0`. Raising refutes it, and so does the sum. This table asks for raising first. -/
@[logic] def raised : N :=
  let a : N := free
  atom!(1 ≤ a) &> atom!(a ≤ 0) &> a
#logic_graph raised
#logic_neg_table raised rules [guardAtom, letFree, guardsClash, freeN]

/-- The same, and this table asks for the sum first. -/
@[logic] def summed : N :=
  let a : N := free
  atom!(1 ≤ a) &> atom!(a ≤ 0) &> a
#logic_graph summed
#logic_neg_table summed rules [freeN, guardAtom, letFree, guardsClash]

/-- `b = a + 1`, `b ≤ c`, `c ≤ a`: the equation is needed with a negative multiplier. -/
@[logic] def equation : N :=
  let a : N := free; let b : N := free; let c : N := free
  atom!(b = a + 1) &> atom!(b ≤ c) &> atom!(c ≤ a) &> a
#logic_graph equation
#logic_neg_table equation rules [guardAtom, letFree, guardsClash, freeN]

/-- The default run of each query. -/
def runR : RunReport raised.ctx raised.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS : RunReport summed.ctx summed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runE : RunReport equation.ctx equation.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M19Client
