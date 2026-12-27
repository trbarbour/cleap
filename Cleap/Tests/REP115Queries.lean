import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP115Queries: queries that draw an unknown in one branch (step REP115)

doc/TASK-LEAN-AFTER-1033.md, "REP115". Only queries. `Cleap/Tests/REP115Client.lean` imports them.
-/

namespace Cleap.Tests.REP115Queries

/-- **`y` is drawn in the branch for `true` only.** The text numbers it 2, and the equality of the other branch 3. The generator
numbers the branch for `false` first, so it has them the other way round. -/
@[logic] def oneSide : Bool :=
  let x : Bool := free; let w : Bool := free
  match x with
  | true => (let y : Bool := free; match y with | true => true | false => false)
  | false => (x =:= w) &> true

/-- The same draw behind a match in its own branch, with a second one below it. -/
@[logic] def deeper : Bool :=
  let x : Bool := free
  match x with
  | true => (let y : Bool := free; match y with
    | true => (let z : Bool := free; match z with | true => true | false => false)
    | false => (x =:= y) &> true)
  | false => true

end Cleap.Tests.REP115Queries
