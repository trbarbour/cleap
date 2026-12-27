import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP105Queries: a third query with the same search at fuel 0 (step REP105)

doc/TASK-LEAN-AFTER-1017.md, "REP105". Only a query. The other two are `cutFirst` and `cutFails` in
`Cleap/Tests/REP96Queries.lean`. `Cleap/Tests/REP105Client.lean` imports both modules.
-/

namespace Cleap.Tests.REP105Queries

/-- As `cutFirst`, but the match on the unknown gives `false`. -/
@[logic] def cutFalse : Bool :=
  let c := (false <|> true); let d := (false <|> true); let x : Bool := free
  match c with | true => (match d with | true => true | false => false) | false => (match x with | true => false | false => false)

end Cleap.Tests.REP105Queries
