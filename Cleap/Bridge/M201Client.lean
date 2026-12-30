import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M201Client: queries with a choice where an alternative's result is a sum (step M201)

doc/TASK-LEAN-AFTER-1508.md M201; doc/reports/REPORT-M201.md. For `Cleap.Tests.M201Tests` and `scripts/m201`.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M201Client

/-- **Opposed**: twice a number that is at least `low`, or a number that is at most `high`. Between them only the requested value is excluded. -/
@[logic] def opposed : N :=
  let low : N := free; let high : N := free; let a : N := free
  (atom!(low ≤ a) &> add a a) <|> (atom!(a ≤ high) &> a)
#logic_graph opposed public low high
#logic_neg_table opposed rules [guardAtom, letFree, guardsClash, alternatives]

/-- **`x + y` beside `x + x`.** The first has two unknowns, the second one of them twice. -/
@[logic] def beside : N :=
  let low : N := free; let x : N := free; let y : N := free
  (atom!(x ≤ low) &> atom!(y ≤ 2) &> add x y) <|> (atom!(low + 2 ≤ x) &> add x x)
#logic_graph beside public low
#logic_neg_table beside rules [guardAtom, letFree, guardsClash, alternatives]

/-- **A name for `x + x`**, used in a guard and in both results: `3x`, or `2x + y`. The table has no evidence about such sums. -/
@[logic] def named : N :=
  let low : N := free; let x : N := free; let y : N := free
  let twice : N := add x x
  (atom!(twice ≤ low) &> add twice x) <|> (atom!(low ≤ y) &> add twice y)
#logic_graph named public low
#logic_neg_table named rules [guardAtom, letFree, guardsClash, alternatives]

/-- **Another name for `x`**: `x + same` is `x + x`, and not a sum of two unknowns as in the second alternative. The guard after the name is guard 2 of the first alternative. -/
@[logic] def twin : N :=
  let low : N := free; let x : N := free; let y : N := free
  (atom!(1 ≤ x) &> (let same : N := x; atom!(same ≤ low) &> add x same)) <|> (atom!(low + 1 ≤ y) &> atom!(low + 1 ≤ x) &> add x y)
#logic_graph twin public low
#logic_neg_table twin rules [guardAtom, letFree, guardsClash, alternatives]

/-- **A guard after a name decides**: `same ≤ low` is guard 2 of the first alternative, and `x + same` is at most `2·low`. -/
@[logic] def later : N :=
  let low : N := free; let x : N := free
  (atom!(1 ≤ x) &> (let same : N := x; atom!(same ≤ low) &> add x same)) <|> (atom!(2 * low + 5 ≤ x) &> x)
#logic_graph later public low
#logic_neg_table later rules [guardAtom, letFree, guardsClash, alternatives]

/-- **A guard before the choice** about both unknowns, and then `x + y` or `x + x`. -/
@[logic] def before : N :=
  let low : N := free; let x : N := free; let y : N := free
  atom!(x + y ≤ low) &> (add x y <|> (atom!(3 ≤ x) &> add x x))
#logic_graph before public low
#logic_neg_table before rules [guardAtom, letFree, guardsClash, alternatives]

/-- **Partly outside**: the second result adds a `match`. -/
@[logic] def partly : N :=
  let low : N := free; let a : N := free; let b : N := free
  (atom!(low ≤ a) &> add a a) <|> (atom!(b ≤ low) &> atom!(low + 1 ≤ b) &> add a (match b with | .zero => .zero | .succ w => w))
#logic_graph partly public low
#logic_neg_table partly rules [guardAtom, letFree, guardsClash, alternatives]

/-- **Three unknowns in one sum**, for which the table has no evidence. -/
@[logic] def many : N :=
  let low : N := free; let x : N := free; let y : N := free; let z : N := free
  (atom!(x ≤ 1) &> atom!(y ≤ 1) &> atom!(z ≤ low) &> add x (add y z)) <|> (atom!(low + 6 ≤ x) &> x)
#logic_graph many public low
#logic_neg_table many rules [guardAtom, letFree, guardsClash, alternatives]

def runO : RunReport opposed.ctx opposed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runB : RunReport beside.ctx beside.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runN : RunReport named.ctx named.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport twin.ctx twin.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runL : RunReport later.ctx later.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runF : RunReport before.ctx before.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runP : RunReport partly.ctx partly.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runM : RunReport many.ctx many.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M201Client
