import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP67Queries: queries that the generator makes, for a client to count (step REP67)

doc/TASK-LEAN-AFTER-811.md, "REP67". The client is `Cleap/Tests/REP67Client.lean`, which imports this module. Here are only the
queries. No proof, and nothing about counts. Where a query needs a last match so that its result is read, the match is written
in the query.
-/

namespace Cleap.Tests.REP67Queries

/-- Two unknown bits that are equal. The result is one of them, and nothing reads it. -/
@[logic] def equalOpen : Bool := let x : Bool := free; let y : Bool := free; (x =:= y) &> y
/-- The same with a last match. -/
@[logic] def equalRead : Bool :=
  let x : Bool := free; let y : Bool := free
  match ((x =:= y) &> y) with | true => true | false => false

/-- One draw that is used twice: a bit against itself. -/
@[logic] def selfDiffers : Bool :=
  let x := (false <|> true)
  match x with | true => (match x with | true => false | false => true) | false => x
/-- The same with a second draw. -/
@[logic] def twoDiffer : Bool :=
  let x := (false <|> true); let y := (false <|> true)
  match x with | true => (match y with | true => false | false => true) | false => y

/-- The match is there, but it reads `x`, and the result is `y`. -/
@[logic] def misplaced : Bool := let x : Bool := free; let y : Bool := free; match x with | true => y | false => y
/-- The match reads the result `y`, and nothing reads `_x`. -/
@[logic] def replaced : Bool := let _x : Bool := free; let y : Bool := free; match y with | true => true | false => false

/-- A bit from outside. If the coin `x` shows `true` the result is a new unknown bit, and otherwise the bit `b`. -/
@[logic] def orElse (b : Bool) : Bool :=
  let x := (false <|> true); let y : Bool := free
  match (match x with | true => y | false => b) with | true => true | false => false
/-- A bit from outside in a guard: `x` must be equal to it. -/
@[logic] def bound (b : Bool) : Bool :=
  let x : Bool := free; let y : Bool := free
  match (x =:= b) &> (match y with | true => x | false => false) with | true => true | false => false

end Cleap.Tests.REP67Queries
