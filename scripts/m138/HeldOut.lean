import Cleap.Bridge.AddRefRec
import Cleap.Bridge.LU1Client
import Cleap.Bridge.NegFind

/-! # Queries that no earlier step asked (step M138): other coefficients, and choices. `measure.py` has the same conditions in Python. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M138.HeldOut

/-- Coins of 3 and 5. -/
@[logic] def coins : N :=
  let n : N := free; let a : N := free; let b : N := free
  atom!(3 * a + 5 * b = n) &> a
#logic_graph coins public n
#logic_neg_table coins rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- Packs of 6, 10 and 15, at most `hi` of the last. -/
@[logic] def packs : N :=
  let n : N := free; let hi : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(6 * a + 10 * b + 15 * c = n) &> atom!(c ≤ hi) &> b
#logic_graph packs public n hi
#logic_neg_table packs rules [guardAtom, letFree, guardsClash, parity, freeN]

/-- Two people whose hours count 2 and 3, and cost 7 and 5. -/
@[logic] def shift : N :=
  let need : N := free; let ada : N := free; let ben : N := free; let a : N := free; let b : N := free
  atom!(need ≤ 2 * a + 3 * b) &> atom!(7 * a ≤ ada) &> atom!(5 * b ≤ ben) &> a
#logic_graph shift public need ada ben
#logic_neg_table shift rules [guardAtom, letFree, guardsClash, freeN]

/-- With a choice of the result. -/
@[logic] def either : N :=
  let n : N := free; let a : N := free; let b : N := free
  atom!(4 * a + 6 * b = n) &> (a <|> b)
#logic_graph either public n
#logic_neg_table either rules [guardAtom, letFree, guardsClash, parity, alternatives, freeN]

/-- With a choice of the guards. -/
@[logic] def split : N :=
  let n : N := free; let a : N := free
  (atom!(5 * a = n) &> a) <|> (atom!(7 * a = n) &> a)
#logic_graph split public n
#logic_neg_table split rules [guardAtom, letFree, guardsClash, parity, alternatives, freeN]

end M138.HeldOut
