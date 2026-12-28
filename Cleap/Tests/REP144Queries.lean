import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP144Queries: queries with unknown pairs of bits (step REP144)

doc/TASK-LEAN-AFTER-1258.md, "REP144". Only queries. `Cleap/Tests/REP144Client.lean` imports them and has their texts.
-/

namespace Cleap.Tests.REP144Queries

/-- **An indirect clash of projections.** If `c` is `false`, then `p`, `q` and `r` have the same first bit, which is `true` in
`p` and `false` in `r`. No bit gets two values. The generator has no `=:=` for pairs, so the equalities are those of the bits. -/
@[logic] def clash : Bool :=
  let c : Bool := free; let p : Bool × Bool := free; let q : Bool × Bool := free; let r : Bool × Bool := free
  match c with
  | true => (match p.2 with | true => true | false => false)
  | false => ((p.1 =:= q.1) &> ((q.1 =:= r.1) &> ((p.1 =:= true) &> ((r.1 =:= false) &> true))))

/-- The same with `true` for `r`, so the branch is live. -/
@[logic] def live : Bool :=
  let c : Bool := free; let p : Bool × Bool := free; let q : Bool × Bool := free; let r : Bool × Bool := free
  match c with
  | true => (match p.2 with | true => true | false => false)
  | false => ((p.1 =:= q.1) &> ((q.1 =:= r.1) &> ((p.1 =:= true) &> ((r.1 =:= true) &> true))))

end Cleap.Tests.REP144Queries
