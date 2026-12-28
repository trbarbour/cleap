import Cleap.Tests.REP106Queries

/-!
# Cleap.Tests.REP146Queries: queries that call with two arguments (step REP146)

doc/TASK-LEAN-AFTER-1258.md (#1314), "REP146". Only queries. `Cleap/Tests/REP146Client.lean` imports them. `bit` is
that of `Cleap/Tests/REP106Queries.lean`.
-/

namespace Cleap.Tests.REP146Queries

open Cleap.Tests.REP106Queries

/-! ## Definitions with two inputs -/

/-- Both are true. The whole body is a match on the first input. -/
@[logic] def and (x y : Bool) : Bool := match x with | true => y | false => false
/-- **The two inputs aren't alike**: the first one is true and the second one isn't. The match is on the second. -/
@[logic] def less (x y : Bool) : Bool := match y with | true => false | false => x
/-- **A draw of the definition's own**, beside both inputs. -/
@[logic] def fresh (x y : Bool) : Bool :=
  let c := (false <|> true)
  match x with | true => (match y with | true => c | false => false) | false => false
@[logic] def flip (x : Bool) : Bool := match x with | true => false | false => true
/-- Only the second input is read, and it is read twice. -/
@[logic] def again (_x y : Bool) : Bool :=
  let z := y
  match y with | true => (match z with | true => true | false => false) | false => false
/-- Two layers: the inputs are passed on in the other order, and one argument is a call that uses both. -/
@[logic] def deep (x y : Bool) : Bool := let u := fresh y x; less u (less x y)
/-- Three inputs. -/
@[logic] def three (x y z : Bool) : Bool := let u := and x y; and u z

/-! ## Callers -/

/-- **One argument used twice** is one draw, and two independent draws are two. -/
@[logic] def same : Bool := let a := bit; and a a
@[logic] def independent : Bool := let a := bit; let b := bit; and a b
@[logic] def direct : Bool := and bit bit
/-- **The second argument refers to an earlier binding.** It can't be true together with the first one. -/
@[logic] def opposite : Bool := let a := bit; and a (flip a)
/-- **The order of the arguments counts**: the first is true in one of four ways, the second in none. The names of the
caller are those of the inputs, the other way round. -/
@[logic] def ordered : Bool := let y := bit; let x := bit; less y (and y x)
@[logic] def swapped : Bool := let y := bit; let x := bit; less (and y x) y
/-- Three draws, one of them of the definition's own. -/
@[logic] def beside : Bool := let a := bit; let b := bit; fresh a b
/-- The same argument twice, beside a draw of the definition: two draws. -/
@[logic] def besideSame : Bool := let a := bit; fresh a a
/-- The first argument is never read. -/
@[logic] def unread : Bool := let a := bit; again bit a
@[logic] def layers : Bool := let a : Bool := free; let b := bit; deep a b
@[logic] def threeArgs : Bool := let a := bit; three a bit a

/-! ## A match on an input whose branch uses fuel -/

/-- The whole body is a match on the second input, and a branch matches again. -/
@[logic] def late (x y : Bool) : Bool :=
  match y with | true => (let z : Bool := free; match z with | true => x | false => false) | false => false
/-- A branch calls `late`. -/
@[logic] def later (x y : Bool) : Bool := match x with | true => late x y | false => false
@[logic] def tooLate : Bool := let a : Bool := free; let b := bit; late b a
@[logic] def latest : Bool := let a : Bool := free; let b : Bool := free; later a b

end Cleap.Tests.REP146Queries
