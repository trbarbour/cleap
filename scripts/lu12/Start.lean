import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Own

-- 1. The query. `size` is given later. Lean looks for `x`. What stands last is the result.
@[logic] def boxes : N :=
  let size : N := free
  let x : N := free
  atom!(1 ≤ x) &> ((atom!(6 * x = size) &> atom!(x ≤ 3) &> x) <|> (atom!(10 * x = size) &> atom!(x ≤ 2) &> add x x))

-- 2. The names that are given with each request.
#logic_graph boxes public size

-- 3. The query's table: the rules that `#logic_neg_show` may use.
#logic_neg_table boxes rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]

-- 4. The limits. Only the name `boxes` changes for another query.
def runBoxes : RunReport boxes.ctx boxes.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

-- 5. The questions.
#logic_neg_find boxes.replyAny (Request.any (boxes.input 20)) runBoxes
#logic_neg_find boxes.reply (Request.value (boxes.input 20) (.ofNat 3)) runBoxes
