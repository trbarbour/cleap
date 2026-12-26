import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP76Queries: new queries for the generated agreement proof (step REP76)

doc/TASK-LEAN-AFTER-867.md, "REP76". Only queries. `Cleap/Tests/REP76Client.lean` imports them.
-/

namespace Cleap.Tests.REP76Queries

/-- A shared result: `z` is used twice, and it depends on two draws. -/
@[logic] def echo : Bool :=
  let x : Bool := free; let y := (false <|> true)
  let z := (match x with | true => y | false => x)
  (z =:= y) &> (match z with | true => true | false => false)

/-- **Substitution**: `x` is used again below the match that read it. -/
@[logic] def again : Bool := let x : Bool := free; match x with | true => (match x with | true => x | false => true) | false => x

/-- One draw against itself. -/
@[logic] def oneDraw : Bool :=
  let x : Bool := free
  match x with | true => (match x with | true => false | false => true) | false => x
/-- Two draws against each other. -/
@[logic] def twoDraws : Bool :=
  let x : Bool := free; let y : Bool := free
  match x with | true => (match y with | true => false | false => true) | false => y

/-- A bit from outside, and a last match. -/
@[logic] def orInput (b : Bool) : Bool :=
  let x := (false <|> true); let y : Bool := free
  let z := (match x with | true => y | false => b)
  match z with | true => true | false => false
/-- The input in a guard. -/
@[logic] def equalInput (b : Bool) : Bool :=
  let x : Bool := free; let y : Bool := free
  match (x =:= b) &> y with | true => x | false => b

/-- The last match reads `x`, and the result is `y`. -/
@[logic] def wrongMatch : Bool := let x : Bool := free; let y : Bool := free; match x with | true => y | false => y

/-- Outside the fragment: a draw in each branch, and a draw below `<|>`. -/
@[logic] def bothBranches : Bool := let x : Bool := free; match x with | true => (false <|> true) | false => (false <|> true)
@[logic] def drawBelow : Bool := let x := ((false <|> true) <|> true); match x with | true => true | false => false

end Cleap.Tests.REP76Queries
