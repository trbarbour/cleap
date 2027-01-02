import Cleap
import Cleap.Std.Bool
import Cleap.Std.Peano
import Cleap.Tests.REP178Queries

/-!
# Cleap.Tests.REP223Queries: queries with two unknown numbers (step REP223)

doc/TASK-LEAN-AFTER-1702.md, "REP223". Only queries. `Cleap/Tests/REP223Client.lean` imports them and counts their paths.
-/

namespace Cleap.Tests.REP223Queries

open Cleap.Std (N)
open Cleap.Tests.REP178Queries

/-- **Two unknown numbers and a bit that both calls get.** -/
@[logic] def twoDeep : Bool :=
  let n : N := free; let k : N := free; let b : Bool := free
  let x : Bool := callingDeep n b; let y : Bool := callingDeep k b
  (match (match x with | true => y | false => false) with | true => true | false => false)
/-- **One unknown number for both calls.** -/
@[logic] def oneDeep : Bool :=
  let n : N := free; let b : Bool := free
  let x : Bool := callingDeep n b; let y : Bool := callingDeep n b
  (match (match x with | true => y | false => false) with | true => true | false => false)
/-- **Two numbers and a bit for each.** -/
@[logic] def fourApart : Bool :=
  let n : N := free; let k : N := free; let b : Bool := free; let c : Bool := free
  let x : Bool := callingDeep n b; let y : Bool := callingDeep k c
  (match (match x with | true => y | false => false) with | true => true | false => false)

end Cleap.Tests.REP223Queries
