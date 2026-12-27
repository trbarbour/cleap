import Cleap.Tests.REP106Queries

/-!
# Cleap.Tests.REP125Queries: queries with more than one layer of calls (step REP125)

doc/TASK-LEAN-AFTER-1147.md (#1203), "REP125". Only queries. `Cleap/Tests/REP125Client.lean` imports them. The first
layer is that of `Cleap/Tests/REP106Queries.lean`: `one`, `two` and `shared` call `bit`.
-/

namespace Cleap.Tests.REP125Queries

open Cleap.Tests.REP106Queries

/-! ## One layer -/

/-- A call as the bit that a match reads, and a call in a branch. -/
@[logic] def inside : Bool := match bit with | true => pair | false => false
/-- A definition without a draw, called below `<|>`, in `=:=` and behind `&>`. -/
@[logic] def around : Bool :=
  let x := (yes <|> false); let y : Bool := free
  (y =:= yes) &> (match x with | true => yes | false => false)

/-! ## Two and three layers -/

/-- Two calls of `two`: four draws. -/
@[logic] def twice : Bool :=
  let x := two; let y := two
  match x with | true => (match y with | true => true | false => false) | false => false
/-- One call of `two`, used twice: two draws. -/
@[logic] def once : Bool :=
  let x := two
  match x with | true => (match x with | true => true | false => false) | false => false
/-- The same definition at two depths: `bit` here and inside `shared`, and a draw of its own between them. -/
@[logic] def depths : Bool :=
  let x := shared; let a : Bool := free; let y := bit
  match a with
  | true => (match x with | true => true | false => false)
  | false => (match y with | true => true | false => false)
/-- Three layers. -/
@[logic] def three : Bool :=
  let x := once; let y := depths
  match x with | true => (match y with | true => false | false => true) | false => false

/-! ## Outside the fragment -/

/-- A definition with a parameter, and a call of it. -/
@[logic] def flip (b : Bool) : Bool := match b with | true => false | false => true
@[logic] def withArgument : Bool := let x := flip true; match x with | true => true | false => false
/-- A type with three values, and a call whose result is one of them. -/
inductive Light | red | amber | green deriving Lifted
@[logic] def light : Light := (Light.red <|> Light.green)
@[logic] def otherResult : Bool := match light with | .red => true | .amber => false | .green => false
/-- A call with a draw below `<|>`. -/
@[logic] def below : Bool := let x := (bit <|> true); match x with | true => true | false => false
/-- A call with a draw in each branch. -/
@[logic] def eitherBranch : Bool := let x : Bool := free; match x with | true => bit | false => bit

end Cleap.Tests.REP125Queries
