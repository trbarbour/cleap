import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M170Value

/-! # Queries that no earlier step asked (step M170). `measure.py` has their guards and results in Python as functions of the names. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M170.HeldBack

/-- Two doublings with one name, a guard between them, and after them an unknown with the name of the first one. (With a third doubling `#logic_graph` stops at Lean's limit.) -/
@[logic] def ladder : N :=
  let lo : N := free; let hi : N := free; let t : N := free
  let u : N := Cleap.Std.add t t
  atom!(lo ≤ u) &>
  let u : N := Cleap.Std.add u u
  let t : N := free
  atom!(u + t ≤ hi) &> atom!(1 ≤ t) &> N.succ (Cleap.Std.add u t)
#logic_graph ladder public lo hi
#logic_neg_table ladder rules [guardAtom, letFree, guardsClash, parity, valueClash]

/-- The guard fixes the total, so one number alone is a result. -/
@[logic] def fixed : N :=
  let n : N := free; let b : N := free; let a : N := free
  let t : N := Cleap.Std.add a b
  atom!(t = n) &> atom!(a ≤ b) &> N.succ t
#logic_graph fixed public n
#logic_neg_table fixed rules [guardAtom, letFree, guardsClash, parity, valueClash]

/-- A named total and a name for a public number, with a coefficient in the guard. The results are the numbers from `3 * p` in steps of 5. -/
@[logic] def tariff : N :=
  let p : N := free; let hi : N := free; let a : N := free
  let base : N := Cleap.Std.add p (Cleap.Std.add p p)
  let two : N := Cleap.Std.add a a
  let all : N := Cleap.Std.add base (Cleap.Std.add two (Cleap.Std.add two a))
  atom!(all ≤ hi) &> all
#logic_graph tariff public p hi
#logic_neg_table tariff rules [guardAtom, letFree, guardsClash, parity, valueClash]

end M170.HeldBack
