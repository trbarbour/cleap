import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M200Client: queries with choices and several inputs (step M200)

doc/TASK-LEAN-AFTER-1508.md M200; doc/reports/REPORT-M200.md. Step M180's `ride` and `pairUp` are used too.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M200Client

/-- **A parcel in a box or in a bag.** A box is for a size from 3 on and weighs three times the size, by a named sum. A bag is for a size from 5 on and weighs twice the size and 1. So a larger size can need more weight, and then less by the other way. -/
@[logic] def parcel : N :=
  let size : N := free; let weight : N := free
  let two : N := add size size
  let box : N := add two size
  (atom!(3 ≤ size) &> atom!(box ≤ weight) &> box) <|> (atom!(5 ≤ size) &> atom!(two + 1 ≤ weight) &> two)
#logic_graph parcel public size weight
#logic_neg_table parcel rules [guardAtom, letFree, guardsClash, alternatives]

/-- Crates of 6 or of 10 under a lid. Without the lid, 8 is as far from the one as from the other. -/
@[logic] def crates : N :=
  let size : N := free; let lid : N := free; let x : N := free
  atom!(1 ≤ x) &> atom!(x ≤ 2) &> ((atom!(6 * x + lid = size) &> x) <|> (atom!(10 * x + lid = size) &> add x x))
#logic_graph crates public size lid
#logic_neg_table crates rules [guardAtom, letFree, guardsClash, alternatives]

/-- **The second alternative isn't read**, since it has a `match`. -/
@[logic] def unread : N :=
  let need : N := free; let most : N := free; let a : N := free; let b : N := free
  (atom!(need ≤ a) &> atom!(a ≤ most) &> a) <|> (atom!(need + 4 ≤ b) &> atom!(b ≤ most) &> (match b with | .zero => a | .succ w => w))
#logic_graph unread public need most
#logic_neg_table unread rules [guardAtom, letFree, guardsClash, alternatives]

/-- The hard equation of step M189 where `need` is at most 5 and `cap` at least 2. Otherwise up to 3. -/
@[logic] def hard : N :=
  let need : N := free; let cap : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  (atom!(need ≤ 5) &> atom!(2 ≤ cap) &> atom!(307 * a + 918 * b + 1684 * c + 690 * d + 865 * e = 3489) &> a) <|> (atom!(need ≤ a) &> atom!(a ≤ 3) &> a)
#logic_graph hard public need cap
#logic_neg_table hard rules [guardAtom, letFree, guardsClash, alternatives]

end Cleap.Bridge.M200Client
