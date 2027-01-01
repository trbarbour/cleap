import Cleap
import Cleap.Std.Bool
import Cleap.Std.Peano
import Cleap.Tests.REP167Queries

/-!
# Cleap.Tests.REP210Queries: a query that gives one draw twice (step REP210)

doc/TASK-LEAN-AFTER-1635.md, "REP210". Only queries. `Cleap/Tests/REP210Client.lean` imports them and counts their paths.
-/

namespace Cleap.Tests.REP210Queries

open Cleap.Std (N)
open Cleap.Tests.REP167Queries

/-- **Both bits of `swap` are one draw.** -/
@[logic] def sameTwice : Bool := let n : N := free; let b : Bool := free; (match swap b n b with | true => true | false => false)
/-- The same with two draws. -/
@[logic] def twoDraws : Bool :=
  let n : N := free; let b : Bool := free; let c : Bool := free; (match swap b n c with | true => true | false => false)

end Cleap.Tests.REP210Queries
