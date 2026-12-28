import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M164Value

/-! # Queries whose guards use a named total, for requested values (step M164). `measure.py` has their guards and results in Python as functions of the names. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M164.HeldValues

/-- A named total in two guards. The unknowns are in the reverse of the alphabet, and each of them has another weight. -/
@[logic] def backward : N :=
  let lo : N := free; let hi : N := free; let c : N := free; let b : N := free; let a : N := free
  let t : N := Cleap.Std.add c (Cleap.Std.add b b)
  atom!(lo ≤ t) &> atom!(t + a ≤ hi) &> atom!(a ≤ 1) &> atom!(2 ≤ c) &> Cleap.Std.add t (Cleap.Std.add a (Cleap.Std.add a a))
#logic_graph backward public lo hi
#logic_neg_table backward rules [guardAtom, letFree, guardsClash, parity, valueClash]

/-- An unknown after a guard, with the name of the first one. The results are even. -/
@[logic] def again : N :=
  let lo : N := free; let hi : N := free; let x : N := free
  let t : N := Cleap.Std.add x x
  atom!(lo ≤ t) &>
  let x : N := free
  let t : N := Cleap.Std.add t (Cleap.Std.add x x)
  atom!(t ≤ hi) &> atom!(3 ≤ x) &> Cleap.Std.add t (Cleap.Std.add x x)
#logic_graph again public lo hi
#logic_neg_table again rules [guardAtom, letFree, guardsClash, parity, valueClash]

/-- Two named totals that are equal, with other parts. -/
@[logic] def balance : N :=
  let n : N := free; let p : N := free; let q : N := free; let r : N := free
  let left : N := Cleap.Std.add p (Cleap.Std.add p p)
  let right : N := Cleap.Std.add q (Cleap.Std.add r r)
  atom!(left = right) &> atom!(p ≤ n) &> atom!(q + 1 ≤ r) &> Cleap.Std.add left q
#logic_graph balance public n
#logic_neg_table balance rules [guardAtom, letFree, guardsClash, parity, valueClash]

/-- A choice between two named totals. -/
@[logic] def fork : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  let t : N := Cleap.Std.add a b
  atom!(lo ≤ t) &> atom!(t ≤ hi) &> (Cleap.Std.add t t <|> N.succ (Cleap.Std.add t t))
#logic_graph fork public lo hi
#logic_neg_table fork rules [guardAtom, letFree, guardsClash, alternatives, parity, valueClash]

end M164.HeldValues
