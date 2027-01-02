import Cleap
import Cleap.Std.Bool
import Cleap.Std.Peano
import Cleap.Tests.REP200Queries
import Cleap.Tests.REP211Queries

/-!
# Cleap.Tests.REP224Queries: queries on definitions that draw pairs (step REP224)

doc/TASK-LEAN-AFTER-1702.md, "REP224". Only queries. `Cleap/Tests/REP224Client.lean` imports them and counts their paths.
-/

namespace Cleap.Tests.REP224Queries

open Cleap.Std (N)
open Cleap.Tests.REP200Queries Cleap.Tests.REP211Queries

/-- Each query has an unknown number and an unknown bit. -/
@[logic] def anyUnknown : Bool := let n : N := free; let b : Bool := free; (match pairUnknown n b with | true => true | false => false)
@[logic] def anyFirst : Bool := let n : N := free; let b : Bool := free; (match onlyFirst n b with | true => true | false => false)
@[logic] def anyIdle : Bool := let n : N := free; let b : Bool := free; (match idlePair n b with | true => true | false => false)
@[logic] def anyClashing : Bool := let n : N := free; let b : Bool := free; (match clashing n b with | true => true | false => false)
@[logic] def anyTwoPairs : Bool := let n : N := free; let b : Bool := free; (match twoPairs n b with | true => true | false => false)
@[logic] def anyNested : Bool := let n : N := free; let b : Bool := free; (match nestedPair n b with | true => true | false => false)

end Cleap.Tests.REP224Queries
