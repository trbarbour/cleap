import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M178Find

/-! # Queries with choices that nothing asked before (step M178). `measure.py` has the guards and results of each alternative in Python, as functions of the names. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M178.Held

/-! ## One guard outside, and guards inside -/

/-- Vans for 7 or cars for 4, at most `most` of them either way. -/
@[logic] def ride : N :=
  let people : N := free; let most : N := free; let v : N := free
  atom!(v ≤ most) &> ((atom!(people ≤ 7 * v) &> atom!(3 ≤ v) &> v) <|> (atom!(people ≤ 4 * v) &> Cleap.Std.add v v))
#logic_graph ride public people most
#logic_neg_table ride rules [guardAtom, letFree, guardsClash, alternatives]

/-- The same, but only the vans are few. -/
@[logic] def rideLoose : N :=
  let people : N := free; let most : N := free; let v : N := free
  (atom!(v ≤ most) &> atom!(people ≤ 7 * v) &> atom!(3 ≤ v) &> v) <|> (atom!(people ≤ 4 * v) &> Cleap.Std.add v v)
#logic_graph rideLoose public people most
#logic_neg_table rideLoose rules [guardAtom, letFree, guardsClash, alternatives]

/-- A fee and a low price, or a high price alone. -/
@[logic] def tariff : N :=
  let need : N := free; let budget : N := free; let u : N := free
  atom!(need ≤ u) &> ((atom!(3 * u + 20 ≤ budget) &> u) <|> (atom!(5 * u ≤ budget) &> atom!(u ≤ 8) &> u))
#logic_graph tariff public need budget
#logic_neg_table tariff rules [guardAtom, letFree, guardsClash, alternatives]

/-! ## More than two, and choices that are named -/

/-- Three packings of `n` things, with an unknown in the second and one in the third. -/
@[logic] def pack3 : N :=
  let n : N := free; let a : N := free; let b : N := free
  (atom!(6 * a + 10 * b = n) &> Cleap.Std.add a b) <|> ((atom!(15 * a = n) &> a) <|> (atom!(14 * a + 21 * b = n) &> atom!(1 ≤ a) &> Cleap.Std.add a b))
#logic_graph pack3 public n
#logic_neg_table pack3 rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

/-- A name for a choice, used twice, and another choice after it: four alternatives. -/
@[logic] def pairUp : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  atom!(a + 3 = b) &>
  let x : N := (a <|> b)
  let t : N := Cleap.Std.add x x
  atom!(lo ≤ t) &> atom!(t + a ≤ hi) &> (t <|> (atom!(b ≤ 4) &> Cleap.Std.add t b))
#logic_graph pairUp public lo hi
#logic_neg_table pairUp rules [guardAtom, letFree, guardsClash, alternatives]

/-- Three named choices: eight alternatives. -/
@[logic] def eight : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(a ≤ 2) &> atom!(b ≤ 5) &>
  let x : N := (a <|> b); let y : N := (a <|> b); let z : N := (a <|> b)
  let t : N := Cleap.Std.add x (Cleap.Std.add y z)
  atom!(lo ≤ t) &> t
#logic_graph eight public lo
#logic_neg_table eight rules [guardAtom, letFree, guardsClash, alternatives]

/-! ## Searches that stop: step M163's trap, whole boxes with a rest that can't be -/

/-- The trap, or a plain way with at most 4. -/
@[logic] def wall : N :=
  let lo : N := free; let r : N := free; let t : N := free; let a : N := free; let b : N := free
  (atom!(lo ≤ t) &> atom!(1700 * a + 1700 * b + r ≤ 1700 * t) &> atom!(1700 * t ≤ 1700 * a + 1700 * b + 1699) &> Cleap.Std.add a b) <|> (atom!(lo ≤ a) &> atom!(a ≤ 4) &> a)
#logic_graph wall public lo r
#logic_neg_table wall rules [guardAtom, letFree, guardsClash, alternatives]

/-- The trap in both alternatives, with other sizes. -/
@[logic] def walls : N :=
  let lo : N := free; let r : N := free; let t : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ t) &> ((atom!(1700 * a + 1700 * b + r ≤ 1700 * t) &> atom!(1700 * t ≤ 1700 * a + 1700 * b + 1699) &> Cleap.Std.add a b)
    <|> (atom!(2300 * a + 2300 * b + r ≤ 2300 * t) &> atom!(2300 * t ≤ 2300 * a + 2300 * b + 2299) &> a))
#logic_graph walls public lo r
#logic_neg_table walls rules [guardAtom, letFree, guardsClash, alternatives]

/-! ## No choice: the reply has to be that of `#logic_neg_find` -/

@[logic] def plain : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  let t : N := Cleap.Std.add a (Cleap.Std.add b b)
  atom!(lo ≤ t) &> atom!(t ≤ hi) &> atom!(3 * a = b) &> t
#logic_graph plain public lo hi
#logic_neg_table plain rules [guardAtom, letFree, guardsClash, parity, freeN]

/-! ## Not searched -/

/-- Nine alternatives. -/
@[logic] def nine : N :=
  let lo : N := free; let a : N := free; let b : N := free; let c : N := free
  let x : N := (a <|> (b <|> c)); let y : N := (a <|> (b <|> c))
  let t : N := Cleap.Std.add x y
  atom!(lo ≤ t) &> atom!(a ≤ 3) &> atom!(b ≤ 3) &> atom!(c ≤ 3) &> t
#logic_graph nine public lo
#logic_neg_table nine rules [guardAtom, letFree, guardsClash, alternatives]

end M178.Held
