import Cleap
import Cleap.Std.Bool
import Cleap.Std.Add

/-!
# Cleap.Tests.REP145Queries: annotations in other places than the body of a query (step REP145)

doc/TASK-LEAN-AFTER-1258.md, "REP145". Only queries. `Cleap/Tests/REP145Client.lean` imports them.
-/

namespace Cleap.Tests.REP145Queries

open Cleap.Std (N)

/-- A nested match in a definition of its own, with a bit from outside. -/
@[logic] def helper (b : Bool) : Bool :=
  match (let y : Bool := free; match y with | true => b | false => true) with
  | true => false
  | false => true

/-- **The nested match is in a definition that the query calls.** -/
@[logic] def caller : Bool := let x : Bool := free; helper x &> true

/-- A nested match in an alternative of a recursion. -/
@[logic] def flips : N → Bool
  | .zero => true
  | .succ n => match (match flips n with | true => false | false => true) with
    | true => true
    | false => false

/-- **The nested match is in a recursion that the query calls.** -/
@[logic] def runner : Bool := let n : N := .succ (.succ .zero); flips n

/-- **The body of a match on a pair is itself a nested match.** The pair is a choice, so the reader asks whether the body looks at
a field first. -/
@[logic] def fieldFirst : Bool :=
  match (((false <|> true), true) : Bool × Bool) with
  | (a, _) => match (match a with | true => false | false => true) with
    | true => true
    | false => false

/-- The same without a nested match inside: the reader has always read this one. -/
@[logic] def fieldPlain : Bool :=
  match (((false <|> true), true) : Bool × Bool) with
  | (a, _) => match a with
    | true => false
    | false => true

/-- One match and nothing else. Its alternatives are spoiled by hand in the tests. -/
@[logic] def onlyBit : Bool := let x : Bool := free; match x with | true => false | false => true

/-- A parameter that no reader takes. -/
@[logic] def hidden {b : Bool} : Bool := b

/-- **Wrong, and to be refused**: the body doesn't look at a field, but at another unknown. -/
@[logic] def fieldLater : Bool :=
  let x : Bool := free
  match (((false <|> true), true) : Bool × Bool) with
  | (a, _) => match (match x with | true => false | false => true) with
    | true => a
    | false => false

end Cleap.Tests.REP145Queries
