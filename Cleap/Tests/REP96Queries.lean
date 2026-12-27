import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP96Queries: queries whose count is exact for too early a term (step REP96)

doc/TASK-LEAN-AFTER-976.md, "REP96". Only queries. `Cleap/Tests/REP96Client.lean` imports them.
-/

namespace Cleap.Tests.REP96Queries

/-- Only coins are matched. That needs no fuel. -/
@[logic] def coins : Bool :=
  let c := (false <|> true); let d := (false <|> true)
  match c with | true => (match d with | true => true | false => false) | false => true

/-- One unknown is matched. -/
@[logic] def known : Bool := let x : Bool := free; match x with | true => true | false => false

/-- Nothing reads `_y`. -/
@[logic] def idle : Bool :=
  let c := (false <|> true); let _y : Bool := free
  match c with | true => true | false => false

/-- The match on the unknown is cut before the search has an answer, since the answers lie below a second coin. -/
@[logic] def cutFirst : Bool :=
  let c := (false <|> true); let d := (false <|> true); let x : Bool := free
  match c with | true => (match d with | true => true | false => false) | false => (match x with | true => true | false => true)

/-- The same, but the match on the unknown can only fail. -/
@[logic] def cutFails : Bool :=
  let c := (false <|> true); let d := (false <|> true); let x : Bool := free
  match c with
  | true => (match d with | true => true | false => false)
  | false => ((match x with | true => false | false => false) &> true)

end Cleap.Tests.REP96Queries
