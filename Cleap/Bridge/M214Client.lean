import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M214Client: queries without a choice whose result is a sum (step M214)

doc/TASK-LEAN-AFTER-1570.md M214; doc/reports/REPORT-M214.md. For `Cleap.Tests.M214Tests` and `scripts/m214`. The first three have the same guards about `x`.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M214Client

/-- **`x + x`**: the even numbers from `2·low` to `2·high`. -/
@[logic] def double : N :=
  let low : N := free; let high : N := free; let x : N := free
  atom!(low ≤ x) &> atom!(x ≤ high) &> add x x
#logic_graph double public low high
#logic_neg_table double rules [guardAtom, letFree, valueGuard, outsideImage, valueClash, guardsClash]

/-- **`x + y`**: every number from `low` to `high + 1`. -/
@[logic] def pair : N :=
  let low : N := free; let high : N := free; let x : N := free; let y : N := free
  atom!(low ≤ x) &> atom!(x ≤ high) &> atom!(y ≤ 1) &> add x y
#logic_graph pair public low high
#logic_neg_table pair rules [guardAtom, letFree, outsideImage, fibreCover, valueClash, guardsClash]

/-- **Another name for `x`**: `x + same` is `x + x`, and guard 2 is about the name. -/
@[logic] def renamed : N :=
  let low : N := free; let high : N := free; let x : N := free
  atom!(low ≤ x) &> (let same : N := x; atom!(same ≤ high) &> add x same)
#logic_graph renamed public low high
#logic_neg_table renamed rules [guardAtom, letFree, valueGuard, outsideImage, valueClash, guardsClash]

/-- **A name for a sum**: the guard `total ≤ high` is about `x + y`, and `y` is at least `x`. -/
@[logic] def total : N :=
  let low : N := free; let high : N := free; let x : N := free; let y : N := free
  let both : N := add x y
  atom!(low ≤ x) &> atom!(x ≤ y) &> atom!(both ≤ high) &> both
#logic_graph total public low high
#logic_neg_table total rules [guardAtom, letFree, outsideImage, fibreCover, valueClash, guardsClash]

/-- **Three unknowns in one sum.** -/
@[logic] def triple : N :=
  let low : N := free; let high : N := free; let x : N := free; let y : N := free; let z : N := free
  atom!(low ≤ x) &> atom!(x ≤ high) &> atom!(y ≤ 1) &> atom!(z ≤ 1) &> add x (add y z)
#logic_graph triple public low high
#logic_neg_table triple rules [guardAtom, letFree, outsideImage, fibreCover, valueClash, guardsClash]

/-- **One unknown three times**: `3x`, through a name for `x + x`. -/
@[logic] def thrice : N :=
  let low : N := free; let high : N := free; let x : N := free
  let twice : N := add x x
  atom!(low ≤ x) &> atom!(x ≤ high) &> add twice x
#logic_graph thrice public low high
#logic_neg_table thrice rules [guardAtom, letFree, valueGuard, outsideImage, valueClash, guardsClash]

def runD : RunReport double.ctx double.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runP : RunReport pair.ctx pair.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runR : RunReport renamed.ctx renamed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runB : RunReport total.ctx total.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport triple.ctx triple.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def run3 : RunReport thrice.ctx thrice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M214Client
