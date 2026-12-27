import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP91Queries: queries that two counting languages share, and some that they don't (step REP91)

doc/TASK-LEAN-AFTER-928.md, "REP91". Only queries. `Cleap/Tests/REP91Client.lean` imports them.
-/

namespace Cleap.Tests.REP91Queries

/-- **A path that ends early**: if `x` is `true` the answer is there, and nobody has asked for `y` and `z`. -/
@[logic] def early : Bool :=
  let x : Bool := free; let y : Bool := free; let z : Bool := free
  match x with | true => true | false => (y =:= z) &> (match z with | true => true | false => false)

/-- An unknown that nothing uses. -/
@[logic] def idle : Bool := let x : Bool := free; let _u : Bool := free; match x with | true => false | false => true

/-- **Three last demands.** Here the result is `y`, and nothing reads it. -/
@[logic] def unread : Bool := let x : Bool := free; let y : Bool := free; (x =:= y) &> y
/-- The same, and a last match reads it. -/
@[logic] def read : Bool :=
  let x : Bool := free; let y : Bool := free
  match ((x =:= y) &> y) with | true => true | false => false
/-- The last match asks for one value only. -/
@[logic] def asked : Bool :=
  let x : Bool := free; let y : Bool := free
  ((x =:= y) &> y) &> true

/-- In step REP76's fragment, and not in the shared one: a coin is a choice, not an unknown. -/
@[logic] def coin : Bool := let x := (false <|> true); match x with | true => true | false => false
/-- The same: a value in an equality. -/
@[logic] def fixed : Bool := let x : Bool := free; (x =:= true) &> true
/-- The same: a name for something that isn't an unknown. -/
@[logic] def named : Bool :=
  let x : Bool := free; let z := (match x with | true => false | false => true)
  match z with | true => true | false => false

end Cleap.Tests.REP91Queries
