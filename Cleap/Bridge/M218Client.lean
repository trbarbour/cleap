import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M218Client: queries with a guard about a whole sum (step M218)

doc/TASK-LEAN-AFTER-1635.md M218; doc/reports/REPORT-M218.md. For `Cleap.Tests.M218Tests` and `scripts/m218`.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M218Client

/-- **`k ≤ a + b`, and the result is `b + a`.** -/
@[logic] def swapped : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + b) &> add b a
#logic_graph swapped public k
#logic_neg_table swapped rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **A strict guard**: `k < a + b`. -/
@[logic] def strict : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k < a + b) &> add a b
#logic_graph strict public k
#logic_neg_table strict rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **The same guard three times as large**, with its terms spread: `3k ≤ 2a + 3b + a`. -/
@[logic] def scaled : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(3 * k ≤ 2 * a + 3 * b + a) &> add a b
#logic_graph scaled public k
#logic_neg_table scaled rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **Other coefficients than the result's**: `k ≤ a + 2b`. Half of `k` is enough. -/
@[logic] def uneven : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + 2 * b) &> add a b
#logic_graph uneven public k
#logic_neg_table uneven rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **Two guards that are both needed**: 3 isn't a result for 5, but each guard alone allows it. -/
@[logic] def crossed : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + 2 * b) &> atom!(k ≤ 2 * a + b) &> add a b
#logic_graph crossed public k
#logic_neg_table crossed rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **The guard is in the first alternative only.** The second has results from `low`. -/
@[logic] def local_ : N :=
  let k : N := free; let low : N := free; let a : N := free; let b : N := free
  (atom!(k ≤ a + b) &> add a b) <|> (atom!(low ≤ a) &> a)
#logic_graph local_ public k low
#logic_neg_table local_ rules [guardAtom, letFree, guardsClash, alternatives]

/-- **An unknown twice in the result**: `a + (a + b)` with `k ≤ 2a + b`. The table has no evidence about such a sum. -/
@[logic] def repeated : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ 2 * a + b) &> add a (add a b)
#logic_graph repeated public k
#logic_neg_table repeated rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

def runA : RunReport swapped.ctx swapped.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS : RunReport strict.ctx strict.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runC : RunReport scaled.ctx scaled.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runU : RunReport uneven.ctx uneven.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runX : RunReport crossed.ctx crossed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runR : RunReport repeated.ctx repeated.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runL : RunReport local_.ctx local_.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M218Client
