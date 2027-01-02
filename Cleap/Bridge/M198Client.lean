import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M198Client: queries whose nearest change stays open in different ways (step M198)

doc/TASK-LEAN-AFTER-1508.md M198; doc/reports/REPORT-M198.md. The hard equations are those of steps M189 and M194.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M198Client

/-- **Two alternatives stop for different reasons.** In the first the second search uses up its steps too, and in the second only its divisions. The third has up to 3. -/
@[logic] def twoStops : N :=
  let need : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  (atom!(need ≤ 5) &> atom!(307 * a + 918 * b + 1684 * c + 690 * d + 865 * e = 3489) &> a) <|>
    ((atom!(need ≤ 4) &> atom!(1981 * a + 182 * b + 315 * c + 354 * d = 6933) &> a) <|> (atom!(need ≤ a) &> atom!(a ≤ 3) &> a))
#logic_graph twoStops public need
#logic_neg_table twoStops rules [guardAtom, letFree, guardsClash, alternatives]

/-- **A far number is found first, and nearer ones stop.** The sum has to be 3,489 exactly for a need of 7 to 5, and may be more below. -/
@[logic] def farFirst : N :=
  let need : N := free; let w : N := free; let z : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  atom!(3 * w + need ≤ 7) &> atom!(z ≤ 4000 * w) &> atom!(307 * a + 918 * b + 1684 * c + 690 * d + 865 * e = 3489 + z) &> a
#logic_graph farFirst public need
#logic_neg_table farFirst rules [guardAtom, letFree, guardsClash]

/-- The number before `b`, or `a` for 0. It is written as a recursion, which no reader reads. A `match` would be read since step M226A. -/
@[logic] def under (a : N) : N → N
  | .zero => a
  | .succ w => let _before : N := under a w; w

/-- **The second alternative isn't read**, since it has such a recursion. -/
@[logic] def unread : N :=
  let need : N := free; let a : N := free; let b : N := free
  (atom!(need ≤ a) &> atom!(a ≤ 3) &> a) <|> (atom!(need ≤ b) &> atom!(b ≤ 9) &> under a b)
#logic_graph unread public need
#logic_neg_table unread rules [guardAtom, letFree, guardsClash, alternatives]

end Cleap.Bridge.M198Client
