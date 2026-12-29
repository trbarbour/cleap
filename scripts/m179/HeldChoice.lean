import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M179Find

/-! # Queries with choices that nothing asked before (step M179). `measure.py` has the guards and results of each alternative in Python, as functions of the names. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M179.Held

/-- Two fares for the same places. Some numbers are the result of both, with other places. -/
@[logic] def fares : N :=
  let need : N := free; let a : N := free
  (atom!(need ≤ 3 * a) &> N.succ (Cleap.Std.add a a)) <|> (atom!(need ≤ 5 * a) &> N.succ (Cleap.Std.add (Cleap.Std.add a a) (Cleap.Std.add a a)))
#logic_graph fares public need
#logic_neg_table fares rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

/-- A choice with a name, used twice, beside `b`: the results are `2·a + b` and `3·b`. -/
@[logic] def parcels : N :=
  let n : N := free; let a : N := free; let b : N := free
  let x : N := (a <|> b)
  atom!(4 * a + 6 * b = n) &> Cleap.Std.add (Cleap.Std.add x x) b
#logic_graph parcels public n
#logic_neg_table parcels rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

/-- Each alternative binds a `d` of its own. -/
@[logic] def shift : N :=
  let lo : N := free
  (let d : N := free; atom!(lo ≤ d) &> atom!(d ≤ lo + 2) &> Cleap.Std.add d d) <|> (let d : N := free; atom!(d + 3 = lo) &> d)
#logic_graph shift public lo
#logic_neg_table shift rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

/-- Three ways and two ways: six alternatives. -/
@[logic] def six : N :=
  let lo : N := free; let a : N := free; let b : N := free; let c : N := free
  let x : N := (a <|> (b <|> c)); let y : N := (a <|> b)
  atom!(a ≤ 2) &> atom!(b = 5) &> atom!(c = 11) &> atom!(lo ≤ x) &> Cleap.Std.add x y
#logic_graph six public lo
#logic_neg_table six rules [guardAtom, letFree, guardsClash, alternatives]

/-- A fixed result, or a sum. -/
@[logic] def gate : N :=
  let need : N := free; let a : N := free
  (atom!(need ≤ 5) &> N.succ (N.succ .zero)) <|> (atom!(need ≤ a) &> atom!(a ≤ 9) &> Cleap.Std.add a a)
#logic_graph gate public need
#logic_neg_table gate rules [guardAtom, letFree, guardsClash, alternatives]

/-- An easy alternative before one that can't be, whose search may stop. The value is a free number there. -/
@[logic] def jam : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free; let y : N := free
  (atom!(need ≤ y) &> atom!(y ≤ 7) &> y) <|> (atom!(3000000000000 ≤ 700000000027 * a + 1100000000053 * b) &> atom!(11 * a + x ≤ 33 * b + 3) &> atom!(1 ≤ x) &> atom!(33 * b + x ≤ 11 * a) &> Cleap.Std.add y y)
#logic_graph jam public need
#logic_neg_table jam rules [guardAtom, letFree, guardsClash, alternatives]

/-- Nine alternatives, one more than the command takes. -/
@[logic] def ninth : N :=
  let lo : N := free; let a : N := free; let b : N := free; let c : N := free
  let x : N := (a <|> (b <|> c)); let y : N := (a <|> (b <|> c))
  atom!(a ≤ 2) &> atom!(b = 5) &> atom!(c = 11) &> atom!(lo ≤ x) &> Cleap.Std.add x y
#logic_graph ninth public lo
#logic_neg_table ninth rules [guardAtom, letFree, guardsClash, alternatives]

end M179.Held
