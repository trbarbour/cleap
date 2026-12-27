import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP108Queries: two queries with a branch that only fails (step REP108)

doc/TASK-LEAN-AFTER-1017.md, "REP108". Only queries. `Cleap/Tests/REP108Client.lean` imports them.
-/

namespace Cleap.Tests.REP108Queries

/-- If `x` is `true` the answer is there. If not, `y` is matched, and nothing comes of it. -/
@[logic] def tail : Bool :=
  let x : Bool := free; let y : Bool := free
  match x with | true => true | false => ((match y with | true => false | false => false) &> true)

/-- Nothing comes of `x`. -/
@[logic] def dead : Bool := let x : Bool := free; (match x with | true => false | false => false) &> true

end Cleap.Tests.REP108Queries
