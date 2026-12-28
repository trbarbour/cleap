import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M163Any

/-! # Queries with named sums that no earlier step asked (step M163). `measure.py` has their guards in Python as functions of the names. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M163.HeldNames

/-! ## Names -/

/-- The unknowns in the reverse of the alphabet. -/
@[logic] def tiers : N :=
  let hi : N := free; let lo : N := free; let c : N := free; let b : N := free; let a : N := free
  let t : N := Cleap.Std.add c (Cleap.Std.add b b)
  atom!(t ≤ hi) &> atom!(lo ≤ b) &> atom!(2 * a + 1 = c) &> Cleap.Std.add t a
#logic_graph tiers public hi lo
#logic_neg_table tiers rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- Three unknowns and a sum with the name `x`, two sums with the name `t`, and the first `x` before the inputs. -/
@[logic] def shades : N :=
  let x : N := free; let lo : N := free; let hi : N := free
  let x : N := Cleap.Std.add x x
  atom!(lo ≤ x) &>
  let t : N := Cleap.Std.add x x
  let x : N := free
  atom!(1 ≤ x) &>
  let t : N := Cleap.Std.add t x
  atom!(t ≤ hi) &>
  let u : N := Cleap.Std.add x x
  let x : N := free
  atom!(3 * x = u) &> Cleap.Std.add t x
#logic_graph shades public lo hi
#logic_neg_table shades rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- An unknown after two doublings and a guard. -/
@[logic] def turns : N :=
  let lo : N := free; let hi : N := free; let b : N := free
  let t : N := Cleap.Std.add b b
  let t : N := Cleap.Std.add t t
  atom!(lo ≤ t) &>
  let a : N := free
  let t : N := Cleap.Std.add t a
  atom!(t ≤ hi) &> atom!(b ≤ 2 * a) &> Cleap.Std.add t a
#logic_graph turns public lo hi
#logic_neg_table turns rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- Two unknowns `b`, and one whose name looks like the one that is displayed for the second. -/
@[logic] def quoted : N :=
  let lo : N := free; let hi : N := free; let b : N := free
  let t : N := Cleap.Std.add b b
  atom!(lo ≤ t) &>
  let b : N := free
  let «b#2» : N := free
  atom!(b = t + 1) &> atom!(«b#2» = b + 3) &>
  let t : N := Cleap.Std.add t (Cleap.Std.add b «b#2»)
  atom!(t ≤ hi) &> t
#logic_graph quoted public lo hi
#logic_neg_table quoted rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- An unknown that nothing reads, between two that matter. -/
@[logic] def spare : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let _u : N := free; let v : N := free
  let t : N := Cleap.Std.add a v
  atom!(lo ≤ t) &> atom!(v + 2 ≤ a) &> atom!(a ≤ hi) &> Cleap.Std.add t v
#logic_graph spare public lo hi
#logic_neg_table spare rules [guardAtom, letFree, guardsClash, parity, freeN]

/-! ## Whole boxes with a rest that can't be, as in step M154's `boxes` -/

/-- Three kinds, 1,200 to a crate. -/
@[logic] def crates : N :=
  let p : N := free; let k : N := free; let t : N := free; let a : N := free; let b : N := free; let c : N := free
  let all : N := Cleap.Std.add a (Cleap.Std.add b c)
  atom!(p ≤ t) &> atom!(1200 * all + k ≤ 1200 * t) &> atom!(1200 * t ≤ 1200 * all + 1199) &> all
#logic_graph crates public p k
#logic_neg_table crates rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- Trays that are sold in pairs, 3,000 to a tray. -/
@[logic] def trays : N :=
  let p : N := free; let k : N := free; let t : N := free; let a : N := free; let b : N := free
  let pairs : N := Cleap.Std.add a a
  let all : N := Cleap.Std.add pairs b
  atom!(p ≤ t) &> atom!(3000 * all + k ≤ 3000 * t) &> atom!(3000 * t ≤ 3000 * all + 2999) &> all
#logic_graph trays public p k
#logic_neg_table trays rules [guardAtom, letFree, guardsClash, valueClash, freeN]

end M163.HeldNames
