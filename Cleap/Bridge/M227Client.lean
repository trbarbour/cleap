import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M227Client: queries where two guards exclude a sum together (step M227)

doc/TASK-LEAN-AFTER-1702.md M227; doc/reports/REPORT-M227.md. For `Cleap.Tests.M227Tests` and `scripts/m227`.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M227Client

/-- **The brief's query**: each guard alone allows 1 for `k = 2`, and both together don't. -/
@[logic] def crossed : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + 2 * b) &> atom!(k ≤ 2 * a + b) &> add a b
#logic_graph crossed public k
#logic_neg_table crossed rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- Only its first guard. -/
@[logic] def first : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + 2 * b) &> add a b
#logic_graph first public k
#logic_neg_table first rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- Only its second guard. -/
@[logic] def second : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ 2 * a + b) &> add a b
#logic_graph second public k
#logic_neg_table second rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **Two guards that count differently**: once the first and twice the second give `3k ≤ 5(a + b)`. -/
@[logic] def uneven : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + 3 * b) &> atom!(k ≤ 2 * a + b) &> add a b
#logic_graph uneven public k
#logic_neg_table uneven rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **The other side**: the two guards are upper limits, and large results are excluded. -/
@[logic] def above : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(a + 2 * b ≤ k) &> atom!(2 * a + b ≤ k) &> add a b
#logic_graph above public k
#logic_neg_table above rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **One of the two is an equation**, which has two rows. -/
@[logic] def equation : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(a + 2 * b = k) &> atom!(k ≤ 2 * a + b) &> add a b
#logic_graph equation public k
#logic_neg_table equation rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **Only whole numbers exclude it**: for `k = 2` and 1, a half for each unknown would do. -/
@[logic] def halves : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + 3 * b) &> atom!(k ≤ 3 * a + b) &> add a b
#logic_graph halves public k
#logic_neg_table halves rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- **The guards are in different alternatives**, so each alternative has the other's results. -/
@[logic] def apart : N :=
  let k : N := free; let a : N := free; let b : N := free
  (atom!(k ≤ a + 2 * b) &> add a b) <|> (atom!(k ≤ 2 * a + b) &> add a b)
#logic_graph apart public k
#logic_neg_table apart rules [guardAtom, letFree, guardsClash, alternatives]

/-- **Both guards are in the first alternative**, and the second has a guard that is enough by itself. -/
@[logic] def beside : N :=
  let k : N := free; let a : N := free; let b : N := free
  (atom!(k ≤ a + 2 * b) &> atom!(k ≤ 2 * a + b) &> add a b) <|> (atom!(k ≤ a) &> a)
#logic_graph beside public k
#logic_neg_table beside rules [guardAtom, letFree, guardsClash, alternatives]

def crossedRun : RunReport crossed.ctx crossed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def firstRun : RunReport first.ctx first.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def secondRun : RunReport second.ctx second.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def unevenRun : RunReport uneven.ctx uneven.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def aboveRun : RunReport above.ctx above.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def equationRun : RunReport equation.ctx equation.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def halvesRun : RunReport halves.ctx halves.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def apartRun : RunReport apart.ctx apart.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def besideRun : RunReport beside.ctx beside.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M227Client
