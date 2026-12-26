import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# The importing client of step M74, private to this directory

Three queries of the source language with public numbers. Their bounds are small, so only the inputs are large.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace M74

/-- A number from `lo` to `hi`, and the two bounds can be told apart: `lo ≤ a`, `a ≤ hi`. -/
@[logic] def between : N :=
  let lo : N := free; let hi : N := free; let a : N := free
  atom!(lo ≤ a) &> atom!(a ≤ hi) &> a
#logic_graph between public lo hi
#logic_neg_table between rules [guardAtom, letFree, guardsClash]
def between.run : RunReport between.ctx between.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- `z` is read by no guard. -/
@[logic] def unused : N :=
  let lo : N := free; let z : N := free; let a : N := free
  atom!(lo ≤ a) &> atom!(a ≤ lo + 1) &> a
#logic_graph unused public lo z
#logic_neg_table unused rules [guardAtom, letFree, guardsClash]
def unused.run : RunReport unused.ctx unused.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- Three guards. The last one alone says that `b` is at most one above `a`. -/
@[logic] def last : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> atom!(b ≤ a + 1) &> b
#logic_graph last public lo
#logic_neg_table last rules [guardAtom, letFree, guardsClash]
def last.run : RunReport last.ctx last.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end M74
