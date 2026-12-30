import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M189Client: an alternative whose first search uses up its steps (steps M189 and M189A)

doc/TASK-LEAN-AFTER-1440.md M189; doc/reports/REPORT-M189.md. The equation is step M182's `wide`. After such an end there is no second search, so step M189 leaves these queries' lines open.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M189Client

/-- Five kinds of parts, for 3,489 exactly, if at most 5 are needed. Or up to 3 of one kind. -/
@[logic] def parts : N :=
  let need : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  (atom!(need ≤ 5) &> atom!(307 * a + 918 * b + 1684 * c + 690 * d + 865 * e = 3489) &> a) <|> (atom!(need ≤ a) &> atom!(a ≤ 3) &> a)
#logic_graph parts public need
#logic_neg_table parts rules [guardAtom, letFree, guardsClash, alternatives]

/-- The same parts, or from 9 on one of another kind. Below 5 only the parts are left. -/
@[logic] def partsOnly : N :=
  let need : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  (atom!(need ≤ 5) &> atom!(307 * a + 918 * b + 1684 * c + 690 * d + 865 * e = 3489) &> a) <|> (atom!(9 ≤ need) &> atom!(need ≤ a) &> atom!(a ≤ 12) &> a)
#logic_graph partsOnly public need
#logic_neg_table partsOnly rules [guardAtom, letFree, guardsClash, alternatives]

end Cleap.Bridge.M189Client
