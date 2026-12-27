import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP106Queries: queries that call other queries (step REP106)

doc/TASK-LEAN-AFTER-1017.md (#1033), "REP106". Only queries. `Cleap/Tests/REP106Client.lean` imports them.
-/

namespace Cleap.Tests.REP106Queries

/-! ## The definitions that are called -/

/-- One draw. -/
@[logic] def bit : Bool := (false <|> true)
/-- One unknown, not read. -/
@[logic] def unknown : Bool := free
/-- An unknown, a draw and a match. -/
@[logic] def pair : Bool := let x : Bool := free; let y := (false <|> true); match x with | true => y | false => false
/-- No draw. -/
@[logic] def yes : Bool := true
/-- No draw, and it fails. -/
@[logic] def never : Bool := false &> true

/-! ## The callers -/

/-- One call. -/
@[logic] def one : Bool := let x := bit; match x with | true => false | false => true
/-- Two calls of the same definition. -/
@[logic] def two : Bool :=
  let x := bit; let y := bit
  match x with | true => (match y with | true => true | false => false) | false => false
/-- One call whose result is used twice. -/
@[logic] def shared : Bool :=
  let x := bit
  match x with | true => (match x with | true => true | false => false) | false => false
/-- An unknown of its own before the call, and another after it. -/
@[logic] def mix : Bool :=
  let a : Bool := free; let b := pair; let c : Bool := free
  match a with
  | true => (match b with | true => true | false => false)
  | false => (match c with | true => true | false => false)
/-- A call without a draw, then an unknown. -/
@[logic] def after : Bool :=
  let x := yes; let y : Bool := free
  match x with | true => (match y with | true => true | false => false) | false => false
/-- A call that fails, on one side, and an unknown. -/
@[logic] def afterNever : Bool :=
  let x := never; let y : Bool := free
  match y with | true => (match x with | true => true | false => false) | false => false
/-- The result of a call, not read. -/
@[logic] def pass : Bool := let x := unknown; x

end Cleap.Tests.REP106Queries
