import Cleap
import Cleap.Std.Bool
import Cleap.Std.Peano
import Cleap.Tests.REP178Queries

/-!
# Cleap.Tests.REP201Queries: a query that draws a number and a bit for `callingDeep` (step REP201)

doc/TASK-LEAN-AFTER-1570.md, "REP201". Only the query. `Cleap/Tests/REP201Client.lean` imports it and counts its paths.
-/

namespace Cleap.Tests.REP201Queries

open Cleap.Std (N)
open Cleap.Tests.REP178Queries

/-- **Both inputs are unknown.** The number is drawn first, so it has the label 0, and the bit has the label 1. The match looks at the
result, since the runtime can't count an answer that is still unknown. -/
@[logic] def anyDeep : Bool :=
  let n : N := free; let b : Bool := free; (match callingDeep n b with | true => true | false => false)

end Cleap.Tests.REP201Queries
