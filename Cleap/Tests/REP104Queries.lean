import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP104Queries: queries whose search is cut (step REP104)

doc/TASK-LEAN-AFTER-1017.md, "REP104". Only queries. `Cleap/Tests/REP104Client.lean` imports them.
-/

namespace Cleap.Tests.REP104Queries

/-- Four assignments: 1 gives `true`, 1 gives `false`, and 2 fail. -/
@[logic] def fails : Bool :=
  let x : Bool := free; let y : Bool := free
  (x =:= y) &> (match x with | true => true | false => false)

/-- `y` is drawn and never read: 2 and 2. -/
@[logic] def unused : Bool :=
  let x : Bool := free; let _y : Bool := free
  match x with | true => true | false => false

/-- **At fuel 0 the match on the unknown is cut**, and the branch for `true` is an answer: 3 and 1. -/
@[logic] def half : Bool :=
  let y := (false <|> true); let x : Bool := free
  match y with | true => true | false => (match x with | true => true | false => false)

end Cleap.Tests.REP104Queries
