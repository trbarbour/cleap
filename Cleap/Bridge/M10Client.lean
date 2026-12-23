import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M10Client: guards that are differences once a bound is known (step M10)

doc/TASK-M10.md T1. Every graph and reply comes through public commands. The other clients are `part`, `chase`
and `under` of `M9Client`.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M10Client

/-- `c + a + 1 ≤ d` with `d ≤ c`: whatever `a` is, `c` and `d` push each other up. -/
@[logic] def grow : N :=
  let a : N := free; let c : N := free; let d : N := free
  atom!(c + a + 1 ≤ d) &> atom!(d ≤ c) &> Cleap.Std.add c d
#logic_graph grow
#logic_neg_table grow rules [guardAtom, letFree, guardsClash]

/-- The bound that would close the cycle comes from a guard: `h ≤ a`, `c + a ≤ d`, `d ≤ c`. -/
@[logic] def later : N :=
  let h : N := free; let a : N := free; let c : N := free; let d : N := free
  atom!(h ≤ a) &> atom!(c + a ≤ d) &> atom!(d ≤ c) &> Cleap.Std.add c d
#logic_graph later public h
#logic_neg_table later rules [guardAtom, letFree, guardsClash]

/-- The default run of each query. -/
def runG : RunReport grow.ctx grow.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runL : RunReport later.ctx later.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M10Client
