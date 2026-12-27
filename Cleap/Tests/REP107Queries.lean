import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP107Queries: queries with failures and cuts (step REP107)

doc/TASK-LEAN-AFTER-1017.md, "REP107". Only queries. `Cleap/Tests/REP107Client.lean` imports them, with two of
`Cleap/Tests/REP96Queries.lean`.
-/

namespace Cleap.Tests.REP107Queries

/-- If `c` is `false`: an empty branch for `d = true`, and a match on `x` for `d = false`. Both of its results are refused. -/
@[logic] def hopeless : Bool :=
  let c := (false <|> true); let d := (false <|> true); let x : Bool := free
  match c with
  | true => (match d with | true => true | false => false)
  | false => (match d with
    | true => ((false =:= true) &> true)
    | false => ((match x with | true => false | false => false) &> true))

/-- The same, but the match on `x` can succeed. -/
@[logic] def hopeful : Bool :=
  let c := (false <|> true); let d := (false <|> true); let x : Bool := free
  match c with
  | true => (match d with | true => true | false => false)
  | false => (match d with
    | true => ((false =:= true) &> true)
    | false => ((match x with | true => true | false => false) &> true))

/-- One of the two results below `x = true` fails. -/
@[logic] def oneFails : Bool :=
  let x := (false <|> true); let y := (false <|> true)
  match x with | true => (match y with | true => ((false =:= true) &> true) | false => true) | false => false

/-- The guard refuses two assignments of four, and no path of the search has them. -/
@[logic] def refused : Bool :=
  let x : Bool := free; let y : Bool := free
  (x =:= y) &> (match x with | true => true | false => false)

end Cleap.Tests.REP107Queries
