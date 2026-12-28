import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M154Any

/-! # Queries with nested and named sums that no earlier step asked (step M154). `measure.py` has the same conditions in Python and tries all numbers. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M154.HeldAny

/-! ## Only the result is nested, and no name is written in the query -/

/-- Three numbers in order between `lo` and `hi`, and their total. -/
@[logic] def trio : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> atom!(b ≤ c) &> atom!(c ≤ hi) &> Cleap.Std.add a (Cleap.Std.add b c)
#logic_graph trio public lo hi
#logic_neg_table trio rules [guardAtom, letFree, guardsClash, parity, freeN]

/-! ## Named sums in guards -/

/-- Packs of 6, 10 and 15 for `n` things, at most `most` packs in all. -/
@[logic] def packs : N :=
  let n : N := free; let most : N := free; let a : N := free; let b : N := free; let c : N := free
  let all : N := Cleap.Std.add a (Cleap.Std.add b c)
  atom!(6 * a + 10 * b + 15 * c = n) &> atom!(all ≤ most) &> all
#logic_graph packs public n most
#logic_neg_table packs rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- Two people on two days. An hour of Ada's costs 7 and counts 3, one of Ben's costs 5 and counts 2. -/
@[logic] def week : N :=
  let need : N := free; let budget : N := free; let most : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  let ada : N := Cleap.Std.add aMon aTue
  let ben : N := Cleap.Std.add bMon bTue
  atom!(aMon ≤ most) &> atom!(aTue ≤ most) &> atom!(bMon ≤ most) &> atom!(bTue ≤ most) &>
  atom!(need ≤ 3 * ada + 2 * ben) &> atom!(7 * ada + 5 * ben ≤ budget) &> Cleap.Std.add ada ben
#logic_graph week public need budget most
#logic_neg_table week rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- One name for two sums, and an unknown that is bound after a guard. -/
@[logic] def steps : N :=
  let lo : N := free; let hi : N := free; let a : N := free
  let t : N := Cleap.Std.add a a
  atom!(lo ≤ t) &>
  let b : N := free
  let t : N := Cleap.Std.add (Cleap.Std.add t b) t
  atom!(t + a ≤ hi) &> atom!(1 ≤ b) &> N.succ (Cleap.Std.add t b)
#logic_graph steps public lo hi
#logic_neg_table steps rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- Two even numbers that differ by `n`. -/
@[logic] def evens : N :=
  let n : N := free; let a : N := free; let b : N := free
  let t : N := Cleap.Std.add a a
  let u : N := Cleap.Std.add b b
  atom!(t = u + n) &> Cleap.Std.add t u
#logic_graph evens public n
#logic_neg_table evens rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- Step M98's boxes of 2,000 pieces with a name for all of them. The search is known to stop at its limit there when `k` isn't 0. -/
@[logic] def boxes : N :=
  let p : N := free; let k : N := free; let t : N := free; let b : N := free; let a : N := free
  let all : N := Cleap.Std.add a b
  atom!(p ≤ t) &> atom!(2000 * all + k ≤ 2000 * t) &> atom!(2000 * t ≤ 2000 * all + 1999) &> all
#logic_graph boxes public p k
#logic_neg_table boxes rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-! ## Not of this form -/

/-- A choice between two named sums. -/
@[logic] def chosen : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  let t : N := Cleap.Std.add a b
  atom!(lo ≤ t) &> atom!(t ≤ hi) &> (Cleap.Std.add t a <|> t)
#logic_graph chosen public lo hi
#logic_neg_table chosen rules [guardAtom, letFree, guardsClash, alternatives, freeN]

/-- A sum with a part that isn't one: the lower of `a` and 1. -/
@[logic] def capped : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  let t : N := Cleap.Std.add a b
  atom!(lo ≤ t) &> atom!(t ≤ hi) &> Cleap.Std.add t (match a with
    | .zero => .zero
    | .succ _ => N.succ .zero)
#logic_graph capped public lo hi
#logic_neg_table capped rules [guardAtom, letFree, guardsClash, letCases, caseZero, caseSucc, freeN]

end M154.HeldAny
