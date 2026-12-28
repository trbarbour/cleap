import Cleap.Tests.REP106Queries

/-!
# Cleap.Tests.REP135Queries: queries that call with an argument (step REP135)

doc/TASK-LEAN-AFTER-1201.md (#1258), "REP135". Only queries. `Cleap/Tests/REP135Client.lean` imports them. `bit` is
that of `Cleap/Tests/REP106Queries.lean`.
-/

namespace Cleap.Tests.REP135Queries

open Cleap.Tests.REP106Queries

/-! ## Definitions with one input -/

/-- The input is read once. -/
@[logic] def flip (x : Bool) : Bool := match x with | true => false | false => true
/-- A draw in a branch, and the input as a result. -/
@[logic] def maybe (x : Bool) : Bool := match x with | true => (false <|> true) | false => x
/-- **The input is used twice**, under two names. -/
@[logic] def twice (x : Bool) : Bool :=
  let y := x
  match x with | true => (match y with | true => true | false => false) | false => false
/-- **The input is ignored.** -/
@[logic] def ignore (_x : Bool) : Bool := true
/-- **The input beside a draw of the definition's own.** -/
@[logic] def fresh (x : Bool) : Bool :=
  let y := (false <|> true)
  match x with | true => (match y with | true => true | false => false) | false => false
/-- A definition that passes its input on: two layers. -/
@[logic] def deep (x : Bool) : Bool :=
  let y := fresh x
  match y with | true => flip x | false => fresh x

/-! ## Callers -/

/-- One shared draw as the argument. -/
@[logic] def usedTwice : Bool := let a := bit; twice a
@[logic] def unused : Bool := let a := bit; ignore a
@[logic] def beside : Bool := let a := bit; fresh a
/-- **One result used twice**, against **two calls** with the same argument, against two calls with an argument each. -/
@[logic] def oneCall : Bool :=
  let a := bit; let u := fresh a
  match u with | true => (match u with | true => true | false => false) | false => false
@[logic] def twoCalls : Bool :=
  let a := bit; let u := fresh a; let v := fresh a
  match u with | true => (match v with | true => true | false => false) | false => false
@[logic] def twoArguments : Bool :=
  let a := bit; let b := bit; let u := fresh a; let v := fresh b
  match u with | true => (match v with | true => true | false => false) | false => false
/-- An argument that isn't a variable: a call, a call of a call, and a match on an unknown. -/
@[logic] def direct : Bool := twice bit
@[logic] def nested : Bool := flip (fresh (flip bit))
@[logic] def matched : Bool := let x : Bool := free; fresh (match x with | true => bit | false => true)
/-- A known argument, and one that is known below a match. -/
@[logic] def known : Bool := let x : Bool := free; match x with | true => fresh x | false => flip true
/-- Two layers with an argument, beside a draw of the caller. -/
@[logic] def layers : Bool :=
  let a : Bool := free; let u := deep a; let b := bit
  match u with | true => b | false => false

/-! ## Outside the fragment -/

/-- The whole body is a match on the input, and a branch matches again. With a name for the input it is in the
fragment. -/
@[logic] def late (x : Bool) : Bool :=
  match x with | true => (let y : Bool := free; match y with | true => true | false => false) | false => false
@[logic] def named (x : Bool) : Bool :=
  let z := x
  match z with | true => (let y : Bool := free; match y with | true => true | false => false) | false => false
@[logic] def tooLate : Bool := let a : Bool := free; late a
/-- Two inputs. -/
@[logic] def both (x y : Bool) : Bool := match x with | true => y | false => false
@[logic] def twoInputs : Bool := let a := bit; both a a
/-- A draw in the argument below `<|>`. -/
@[logic] def drawBelow : Bool := let u := (flip bit <|> true); match u with | true => true | false => false

end Cleap.Tests.REP135Queries
