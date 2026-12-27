import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP114Queries: one query whose answers say the same (step REP114)

doc/TASK-LEAN-AFTER-1033.md, "REP114". Only a query. `Cleap/Tests/REP114Client.lean` imports it, with those of steps REP104 and
REP107.
-/

namespace Cleap.Tests.REP114Queries

/-- Both choices of `c` give `true`, one after a match on `x`. Nothing reads `_y`, and one result below `x` fails. -/
@[logic] def twice : Bool :=
  let c := (false <|> true); let x : Bool := free; let _y : Bool := free
  match c with | true => true | false => ((match x with | true => true | false => false) &> true)

end Cleap.Tests.REP114Queries
