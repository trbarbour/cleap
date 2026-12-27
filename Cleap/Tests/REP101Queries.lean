import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP101Queries: queries in which the generator changes labels (step REP101)

doc/TASK-LEAN-AFTER-976.md, "REP101". Only queries. `Cleap/Tests/REP101Client.lean` imports them.
-/

namespace Cleap.Tests.REP101Queries

/-- **An equality in each branch.** The generator numbers the one for `false` first. The unknowns are all in front. -/
@[logic] def swapped : Bool :=
  let x : Bool := free; let y : Bool := free; let z : Bool := free; let w : Bool := free
  match x with
  | true => (y =:= z) &> (match y with | true => true | false => false)
  | false => (z =:= w) &> true

/-- The same with another last demand: only `true` is an answer. -/
@[logic] def demanded : Bool :=
  let x : Bool := free; let y : Bool := free; let z : Bool := free; let w : Bool := free
  (match x with
  | true => (y =:= z) &> (match y with | true => true | false => false)
  | false => (z =:= w) &> true) &> true

/-- The same, and nothing reads `y`. -/
@[logic] def unread : Bool :=
  let x : Bool := free; let y : Bool := free; let z : Bool := free; let w : Bool := free
  match x with
  | true => (y =:= z) &> y
  | false => (z =:= w) &> true

/-- **An unknown in each branch.** The generator numbers the one for `false` first. -/
@[logic] def inside : Bool :=
  let x : Bool := free
  match x with
  | true => (let y : Bool := free; match y with | true => true | false => false)
  | false => (let z : Bool := free; match z with | true => true | false => true)

end Cleap.Tests.REP101Queries
