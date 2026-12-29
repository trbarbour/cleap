import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP156Queries: queries that draw a pair of bits (step REP156)

doc/TASK-LEAN-AFTER-1314.md, "REP156". Only queries. `Cleap/Tests/REP156Client.lean` imports them and has their texts.
-/

namespace Cleap.Tests.REP156Queries

/-- **The query of the brief**: one pair, and its first bit is looked at twice, by a match and by an equality. The unknowns `_u`
and `_w` are never read. -/
@[logic] def twice : Bool :=
  let _u : Bool := free; let p : Bool × Bool := free; let _w : Bool × Bool := free
  match p.1 with
  | true => ((p.1 =:= true) &> (p.2 &> true))
  | false => ((p.1 =:= p.2) &> false)

/-- A match on the pair itself, with a projection of the same pair below it. -/
@[logic] def opened : Bool :=
  let p : Bool × Bool := free
  match p with
  | (a, b) => ((p.1 =:= b) &> (match a with | true => true | false => false))

/-- **An indirect conflict**: the bits of `p` are equal, the first one is `true` and the second one `false`. -/
@[logic] def conflict : Bool :=
  let c : Bool := free; let p : Bool × Bool := free
  match c with
  | true => (match p.2 with | true => true | false => false)
  | false => ((p.1 =:= p.2) &> ((p.1 =:= true) &> ((p.2 =:= false) &> true)))

/-- The same with the first two equalities exchanged. It has the same counts. -/
@[logic] def exchanged : Bool :=
  let c : Bool := free; let p : Bool × Bool := free
  match c with
  | true => (match p.2 with | true => true | false => false)
  | false => ((p.1 =:= true) &> ((p.1 =:= p.2) &> ((p.2 =:= false) &> true)))

/-- The conflict with eight pairs that nobody reads. -/
@[logic] def wide : Bool :=
  let c : Bool := free; let p : Bool × Bool := free
  let _a : Bool × Bool := free; let _b : Bool × Bool := free; let _d : Bool × Bool := free; let _e : Bool × Bool := free
  let _f : Bool × Bool := free; let _g : Bool × Bool := free; let _h : Bool × Bool := free; let _i : Bool × Bool := free
  match c with
  | true => (match p.2 with | true => true | false => false)
  | false => ((p.1 =:= p.2) &> ((p.1 =:= true) &> ((p.2 =:= false) &> true)))

end Cleap.Tests.REP156Queries
