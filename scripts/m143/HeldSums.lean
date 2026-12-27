import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M143Sums

/-! # Sums that no earlier step asked (step M143). `measure.py` has the same conditions in Python and tries all numbers. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M143.HeldSums

/-- How many coins of 3 and 5? Two unknowns, with coefficients in the guard. -/
@[logic] def coins : N :=
  let n : N := free; let a : N := free; let b : N := free
  atom!(3 * a + 5 * b = n) &> Cleap.Std.add a b
#logic_graph coins public n
#logic_neg_table coins rules [guardAtom, letFree, guardsClash, valueClash, fibreCover, parity, freeN]

/-- How many packs of 6, 10 and 15, at most `hi` of the last? -/
@[logic] def packs : N :=
  let n : N := free; let hi : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(6 * a + 10 * b + 15 * c = n) &> atom!(c ≤ hi) &> Cleap.Std.add a (Cleap.Std.add b c)
#logic_graph packs public n hi
#logic_neg_table packs rules [guardAtom, letFree, guardsClash, valueClash, fibreCover, parity, freeN]

/-- `2a + b + 1` with `b ≤ a ≤ hi`: one unknown twice, the other once. -/
@[logic] def mixed : N :=
  let hi : N := free; let a : N := free; let b : N := free
  atom!(a ≤ hi) &> atom!(b ≤ a) &> N.succ (Cleap.Std.add a (Cleap.Std.add b a))
#logic_graph mixed public hi
#logic_neg_table mixed rules [guardAtom, letFree, guardsClash, valueClash, outsideImage, fibreCover, freeN]

/-- `2a + 2b` with `lo ≤ a + b ≤ hi`: both twice. -/
@[logic] def doubled : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a + b) &> atom!(a + b ≤ hi) &> Cleap.Std.add (Cleap.Std.add a b) (Cleap.Std.add b a)
#logic_graph doubled public lo hi
#logic_neg_table doubled rules [guardAtom, letFree, guardsClash, valueClash, outsideImage, fibreCover, freeN]

/-- `a + b + p`, a sum with a public number, where `a` and `b` differ by at least `p`. -/
@[logic] def shifted : N :=
  let p : N := free; let hi : N := free; let a : N := free; let b : N := free
  atom!(a + p ≤ b) &> atom!(b ≤ hi) &> Cleap.Std.add (Cleap.Std.add a b) p
#logic_graph shifted public p hi
#logic_neg_table shifted rules [guardAtom, letFree, guardsClash, valueClash, fibreCover, freeN]

/-- Two alternatives with sums. The search isn't for this one. -/
@[logic] def either : N :=
  let n : N := free; let a : N := free; let b : N := free
  (atom!(a ≤ n) &> Cleap.Std.add a a) <|> (atom!(b ≤ n) &> N.succ (Cleap.Std.add b b))
#logic_graph either public n
#logic_neg_table either rules [guardAtom, letFree, alternatives, outsideImage, valueClash, fibreCover, freeN]

end M143.HeldSums
