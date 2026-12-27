import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP85Queries: queries whose labels the generator orders in its own way (step REP85)

doc/TASK-LEAN-AFTER-928.md, "REP85". The client is `Cleap/Tests/REP85Client.lean`, which imports this module. Here are only the
queries. Each has a draw in a branch or below an operand, where the generator's labels are not in the order of the text.
-/

namespace Cleap.Tests.REP85Queries

/-- **Both branches draw**, and not equally often. The branch for `true` has a draw that nothing reads. -/
@[logic] def bothDraw : Bool :=
  let x : Bool := free
  match x with | true => (let _u : Bool := free; (false <|> true)) | false => (true <|> true)

/-- **An equality below an equality**, with a draw inside the inner one. -/
@[logic] def nestedEq : Bool :=
  let x : Bool := free
  match ((x =:= free) =:= true) &> x with | true => true | false => false

/-- **An alias** in a branch: `y` is bound to a draw that is made below the operator. -/
@[logic] def aliased : Bool :=
  let x : Bool := free; let y : Bool := free
  match x with | true => (match ((y =:= free) &> y) with | true => false | false => true) | false => (false <|> true)

/-- Draws below an operand of `<|>`. -/
@[logic] def below : Bool :=
  let x : Bool := ((false <|> true) <|> free)
  match x with | true => true | false => false

end Cleap.Tests.REP85Queries
