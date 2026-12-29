import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M174Divide

/-! # Queries with remainders that no earlier step asked (step M174). `measure.py` has their guards and results in Python as functions of the names. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M174.HeldGaps

/-! ## Rows with a common divisor -/

/-- Two bounds of one number, taken 900 times and 1,350 times, with a named total. The whole numbers between them are those with a rest of 0. -/
@[logic] def pallets : N :=
  let k : N := free; let m : N := free; let y : N := free; let b : N := free; let a : N := free
  let x : N := Cleap.Std.add a (Cleap.Std.add b b)
  atom!(900 * x + k ≤ 900 * y) &> atom!(1350 * y ≤ 1350 * x + m) &> y
#logic_graph pallets public k m
#logic_neg_table pallets rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- An equation in thousands: 1,500 and 2,100 have the common divisor 300. -/
@[logic] def invoice : N :=
  let n : N := free; let a : N := free; let b : N := free
  atom!(1500 * a + 2100 * b = n) &> Cleap.Std.add a b
#logic_graph invoice public n
#logic_neg_table invoice rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- Two gaps with other sizes, and an unknown after a guard. One rest is enough for "no result". -/
@[logic] def shelves : N :=
  let k : N := free; let l : N := free; let t : N := free; let a : N := free
  atom!(1700 * a + k ≤ 1700 * t) &> atom!(1700 * t ≤ 1700 * a + 1699) &>
  let u : N := free
  atom!(2600 * a + l ≤ 2600 * u) &> atom!(2600 * u ≤ 2600 * a + 2599) &> Cleap.Std.add t u
#logic_graph shelves public k l
#logic_neg_table shelves rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The same as a small one, which the search answers without help. -/
@[logic] def dozens : N :=
  let k : N := free; let t : N := free; let a : N := free
  atom!(12 * a + k ≤ 12 * t) &> atom!(12 * t ≤ 12 * a + 11) &> t
#logic_graph dozens public k
#logic_neg_table dozens rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-! ## Not every row that matters has a common divisor -/

/-- `x` is a multiple of 2,000, and has the rest `k`. That needs both equations, and neither has a common divisor. -/
@[logic] def carried : N :=
  let k : N := free; let x : N := free; let a : N := free; let b : N := free
  atom!(x = 2000 * a) &> atom!(x = 2000 * b + k) &> x
#logic_graph carried public k
#logic_neg_table carried rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The boxes with loose pieces, at least one, in the first sum. Only the second row has a common divisor. -/
@[logic] def loose : N :=
  let k : N := free; let h : N := free; let t : N := free; let a : N := free; let r : N := free
  atom!(2000 * a + r + k ≤ 2000 * t) &> atom!(2000 * t ≤ 2000 * a + h) &> atom!(1 ≤ r) &> t
#logic_graph loose public k h
#logic_neg_table loose rules [guardAtom, letFree, guardsClash, valueClash, freeN]

end M174.HeldGaps
