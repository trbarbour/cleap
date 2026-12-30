import Cleap.Bridge.M180Client

/-!
# Cleap.Bridge.M188Client: queries for one requested number under a change (step M188)

doc/TASK-LEAN-AFTER-1440.md M188; doc/reports/REPORT-M188.md. `Cleap.Tests.M188Tests` asks `#logic_neg_find (changing := x)` about them, for one value. Step M180's queries are used too.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M188Client

/-- `M180Client.boxes` with its alternatives in the other order. -/
@[logic] def turned : N :=
  let size : N := free; let x : N := free
  atom!(1 ≤ x) &> ((atom!(10 * x = size) &> atom!(x ≤ 2) &> add x x) <|> (atom!(6 * x = size) &> atom!(x ≤ 3) &> x))
#logic_graph turned public size
#logic_neg_table turned rules [guardAtom, letFree, guardsClash, alternatives]

/-- What is left of a stock after 3 or after 5 were taken. With nothing in stock nothing is left either. -/
@[logic] def rest : N :=
  let stock : N := free; let r : N := free
  (atom!(r + 3 = stock) &> r) <|> ((atom!(r + 5 = stock) &> r) <|> (atom!(stock = 0) &> atom!(r = 0) &> r))
#logic_graph rest public stock
#logic_neg_table rest rules [guardAtom, letFree, guardsClash, alternatives]

/-- As `M180Client.late`, with another result in the alternative whose search stops: 1, if there were one. The other alternative has the result 1 only up to `need` = 1. -/
@[logic] def nearer : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ 5) &> atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> x) <|> (atom!(need ≤ a) &> atom!(a ≤ 3) &> a)
#logic_graph nearer public need
#logic_neg_table nearer rules [guardAtom, letFree, guardsClash, alternatives]

/-- No choice, and a name for the result: the hours of two days, at most `cap` on each. -/
@[logic] def total : N :=
  let need : N := free; let cap : N := free; let a : N := free; let b : N := free
  let t : N := add a b
  atom!(need ≤ t) &> atom!(a ≤ cap) &> atom!(b ≤ cap) &> t
#logic_graph total public need cap
#logic_neg_table total rules [guardAtom, letFree, guardsClash]

end Cleap.Bridge.M188Client
