import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP123Queries: a query with two cuts that can only fail, in a large world (step REP123)

doc/TASK-LEAN-AFTER-1147.md, "REP123". Only a query. `Cleap/Tests/REP123Client.lean` imports it.
-/

namespace Cleap.Tests.REP123Queries

/-- If `a` or `b` is `false`, a demand asks for a match that never gives `true`. The 24 last unknowns are never read, and each
doubles the world: it has 2 ^ 28 assignments. -/
@[logic] def wide : Bool :=
  let a := (false <|> true); let b := (false <|> true); let d := (false <|> true); let x : Bool := free
  let _u0 : Bool := free; let _u1 : Bool := free; let _u2 : Bool := free; let _u3 : Bool := free
  let _u4 : Bool := free; let _u5 : Bool := free; let _u6 : Bool := free; let _u7 : Bool := free
  let _u8 : Bool := free; let _u9 : Bool := free; let _u10 : Bool := free; let _u11 : Bool := free
  let _u12 : Bool := free; let _u13 : Bool := free; let _u14 : Bool := free; let _u15 : Bool := free
  let _u16 : Bool := free; let _u17 : Bool := free; let _u18 : Bool := free; let _u19 : Bool := free
  let _u20 : Bool := free; let _u21 : Bool := free; let _u22 : Bool := free; let _u23 : Bool := free
  match a with
  | true => (match b with
    | true => (match d with | true => true | false => false)
    | false => ((match x with | true => false | false => false) &> true))
  | false => ((match x with | true => false | false => false) &> true)

end Cleap.Tests.REP123Queries
