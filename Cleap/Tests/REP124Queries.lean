import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP124Queries: queries for the generated agreement in the generator's order (step REP124)

doc/TASK-LEAN-AFTER-1147.md, "REP124". Only queries. `Cleap/Tests/REP124Client.lean` imports them.
-/

namespace Cleap.Tests.REP124Queries

/-- **Draws in every place where the order matters**: in both branches, below `<|>`, below `=:=`, and in a shared match. -/
@[logic] def every : Bool :=
  let x : Bool := free
  let z := (match x with
    | true => ((false <|> true) <|> x)
    | false => (let y : Bool := free; y))
  match z with
  | true => (let w : Bool := free; ((w <|> x) =:= z) &> true)
  | false => (x =:= (false <|> true)) &> false

/-- **A bit from outside**, with an unknown in one branch and an equality in the other. -/
@[logic] def outside (b : Bool) : Bool :=
  let x : Bool := free
  match x with
  | true => (let y : Bool := free; match y with | true => true | false => b)
  | false => (x =:= b) &> true

/-- The result isn't a bit. -/
@[logic] def pairOf : Bool × Bool := let x : Bool := free; (x, x)

/-- An unknown of another type. The match on it is no match on a bit. -/
@[logic] def otherType : Bool := let p : Bool × Bool := free; match p with | (a, _) => a

/-- Two bits from outside. -/
@[logic] def twoInputs (b c : Bool) : Bool := (b =:= c) &> true

/-- **A nested term**: a match on a match that draws. The reader takes it since step REP145. -/
@[logic] def nested : Bool :=
  let x : Bool := free
  match (let y : Bool := free; match y with | true => x | false => true) with
  | true => true
  | false => false

end Cleap.Tests.REP124Queries
