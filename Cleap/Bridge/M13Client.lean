import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M13Client: a sum of three guards, and two systems that fractions satisfy (step M13)

doc/TASK-M13.md M13.1, M13.2. The graph and the replies come through public commands. `gap` and `gapSum` of `M12Client` are
the pair of tables for a sum of two guards.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M13Client

/-- Three guards that say `a + b + 18 ≤ a + b` together, and no two of them say anything. The table's own proposer for `freeN` looks
at two guards at a time. -/
@[logic] def round3 : N :=
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(a + b + 9 ≤ c) &> atom!(c + 9 ≤ d) &> atom!(d ≤ a + b) &> Cleap.Std.add a b
#logic_graph round3
#logic_neg_table round3 rules [guardAtom, letFree, guardsClash, freeN]

/-- The same with the multipliers supplied. -/
@[logic] def round3H : N :=
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(a + b + 9 ≤ c) &> atom!(c + 9 ≤ d) &> atom!(d ≤ a + b) &> Cleap.Std.add a b
#logic_graph round3H
#logic_neg_table round3H rules [guardAtom, letFree, guardsClash, freeN] hints ([.freeN 4 [1, 1, 1]])

/-- The control of the brief. With one half for each of the four every guard holds, so no sum of them refutes it. In numbers there
is no result, and raising shows it in each of the two cases of `1 ≤ a + b`. -/
@[logic] def control : N :=
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(1 ≤ a + b) &> atom!(a ≤ c) &> atom!(a + c ≤ 1) &> atom!(b ≤ d) &> atom!(b + d ≤ 1) &> Cleap.Std.add a b
#logic_graph control
#logic_neg_table control rules [guardAtom, letFree, guardsClash, freeN]

/-- The same idea where raising has no end: `u + v + a ≤ w` and `w + a ≤ u + v + 1` say `2a ≤ 1`, and so for `b`. One half for
`a`, `b` and `w` satisfies every guard. -/
@[logic] def halves : N :=
  let a : N := free; let b : N := free; let u : N := free; let v : N := free; let w : N := free
  atom!(1 ≤ a + b) &> atom!(u + v + a ≤ w) &> atom!(w + a ≤ u + v + 1) &> atom!(u + v + b ≤ w) &> atom!(w + b ≤ u + v + 1) &>
    Cleap.Std.add a b
#logic_graph halves
#logic_neg_table halves rules [guardAtom, letFree, guardsClash, freeN]

/-- The two guards about `a` alone, with `a` as the result: only 0. -/
@[logic] def pinned : N :=
  let a : N := free; let u : N := free; let v : N := free; let w : N := free
  atom!(u + v + a ≤ w) &> atom!(w + a ≤ u + v + 1) &> a
#logic_graph pinned
#logic_neg_table pinned rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The default run of each query. -/
def run3 : RunReport round3.ctx round3.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def run3H : RunReport round3H.ctx round3H.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runC : RunReport control.ctx control.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runH : RunReport halves.ctx halves.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runP : RunReport pinned.ctx pinned.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M13Client
