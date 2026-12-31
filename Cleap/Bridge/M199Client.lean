import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M199Client: guards with a large common divisor, for a change of an input (step M199A)

doc/trace/M199A.md; doc/reports/REPORT-M199A.md. `Cleap.Tests.M199Tests` asks `#logic_neg_find (changing := x)` about them.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M199Client

/-- Screws come in bags of 3,500 and in boxes of 7,000. `bags` have to fit into the boxes, with 1 screw to 1,200 left over. **No number of bags does it**: what is left over is a multiple of 3,500. -/
@[logic] def screws : N :=
  let bags : N := free; let boxes : N := free
  atom!(3500 * bags + 1 ≤ 7000 * boxes) &> atom!(7000 * boxes ≤ 3500 * bags + 1200) &> boxes
#logic_graph screws public bags
#logic_neg_table screws rules [guardAtom, letFree, guardsClash]

/-- With up to 3,600 screws left over **an odd number of bags** does it. -/
@[logic] def loose : N :=
  let bags : N := free; let boxes : N := free
  atom!(3500 * bags + 1 ≤ 7000 * boxes) &> atom!(7000 * boxes ≤ 3500 * bags + 3600) &> boxes
#logic_graph loose public bags
#logic_neg_table loose rules [guardAtom, letFree, guardsClash]

end Cleap.Bridge.M199Client
