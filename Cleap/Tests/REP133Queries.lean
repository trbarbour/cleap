import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP133Queries: queries whose failures are found in the text (step REP133)

doc/TASK-LEAN-AFTER-1201.md, "REP133". Only queries. `Cleap/Tests/REP133Client.lean` imports them, with those of
`Cleap/Tests/REP107Queries.lean`, `REP115Queries.lean`, `REP123Queries.lean` and `REP124Queries.lean`.
-/

namespace Cleap.Tests.REP133Queries

/-- **An indirect clash**: if `c` is `false`, then `x = y`, `y = z`, `x` is `true` and `z` is `false`. No unknown gets two values.
-/
@[logic] def clash : Bool :=
  let c := (false <|> true); let x : Bool := free; let y : Bool := free; let z : Bool := free
  match c with
  | true => (match y with | true => true | false => false)
  | false => ((x =:= y) &> ((y =:= z) &> ((x =:= true) &> ((z =:= false) &> true))))

/-- The same with `z` as `true`. So the branch is live, and a part of it succeeds. -/
@[logic] def noClash : Bool :=
  let c := (false <|> true); let x : Bool := free; let y : Bool := free; let z : Bool := free
  match c with
  | true => (match y with | true => true | false => false)
  | false => ((x =:= y) &> ((y =:= z) &> ((x =:= true) &> ((z =:= true) &> true))))

/-- Behind an equality only the part with `x = y = false` fails, so a failing path has an equality in it. -/
@[logic] def behind : Bool :=
  let x : Bool := free; let y : Bool := free
  (x =:= y) &> (match x with | true => true | false => ((false =:= true) &> true))

end Cleap.Tests.REP133Queries
