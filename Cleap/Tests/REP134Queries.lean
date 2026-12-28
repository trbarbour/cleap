import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP134Queries: queries with a match on an expression that has a match in it (step REP134)

doc/TASK-LEAN-AFTER-1201.md, "REP134". Only queries. `Cleap/Tests/REP134Client.lean` imports them.
-/

namespace Cleap.Tests.REP134Queries

/-- **One name for two unknowns.** The inner `x` is not the outer one, and after the inner match `x` is the outer one again. -/
@[logic] def shadow : Bool :=
  let x : Bool := free
  match (let x : Bool := free; match x with | true => false | false => true) with
  | true => x &> true
  | false => false

/-- The same query with a name for each unknown. -/
@[logic] def apart : Bool :=
  let x : Bool := free
  match (let y : Bool := free; match y with | true => false | false => true) with
  | true => x &> true
  | false => false

/-- **An unknown and an equality, each in one branch of the inner match**, and an unknown in a branch of the outer one. -/
@[logic] def branchDraw : Bool :=
  let x : Bool := free
  match (let y : Bool := x; match y with
    | true => (let z : Bool := free; z)
    | false => (x =:= (false <|> true))) with
  | true => x &> true
  | false => (let w : Bool := free; w &> false)

/-- The same, with a name for the shared bit in place of the nested term. -/
@[logic] def named : Bool :=
  let x : Bool := free
  let d := (let y : Bool := x; match y with
    | true => (let z : Bool := free; z)
    | false => (x =:= (false <|> true)))
  match d with
  | true => x &> true
  | false => (let w : Bool := free; w &> false)

/-- **A match in a match in a match.** -/
@[logic] def three : Bool :=
  match (let y : Bool := free
    match (let z : Bool := free; match z with | true => y | false => false) with
    | true => false
    | false => y) with
  | true => (let w : Bool := free; w &> true)
  | false => false

/-- **With a bit from outside**, read in the inner match and again in a branch of the outer one. -/
@[logic] def outsideIn (b : Bool) : Bool :=
  match (let y : Bool := free; match y with | true => b | false => (let z : Bool := free; (z =:= b))) with
  | true => (let w : Bool := free; (w <|> b) &> true)
  | false => b

/-- The result can be the unknown itself. -/
@[logic] def leftOpen : Bool :=
  let x : Bool := free
  match (let y : Bool := free; match y with | true => x | false => true) with
  | true => x
  | false => false

/-- Two scrutinees, below a nested match. -/
@[logic] def twoAtOnce : Bool :=
  let x : Bool := free
  match (let y : Bool := free; match x, y with | true, true => true | _, _ => false) with
  | true => true
  | false => x

/-- A nested match on a pair. -/
@[logic] def pairIn : Bool :=
  match (let p : Bool × Bool := free; match p with | (a, _) => a) with
  | true => true
  | false => false

/-- A nested match with two bits from outside. -/
@[logic] def twoIn (b c : Bool) : Bool :=
  match (match b with | true => c | false => (let y : Bool := free; y)) with
  | true => true
  | false => false

/-- A nested match that draws nothing, so its program takes no supply of names. -/
@[logic] def noDraw (b : Bool) : Bool :=
  match (match b with | true => false | false => true) with
  | true => true
  | false => false

end Cleap.Tests.REP134Queries
