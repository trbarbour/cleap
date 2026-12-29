import Cleap
import Cleap.Std.Bool

/-!
# Cleap.Tests.REP166Queries: more queries over bits and pairs of bits, for the reader (step REP166)

doc/TASK-LEAN-AFTER-1379.md, "REP166". Only queries. `Cleap/Tests/REP166Client.lean` imports them and reads them.
-/

namespace Cleap.Tests.REP166Queries

/-- **Reversed equalities**: the known bit is on the left. Then the same two places the other way round. -/
@[logic] def reversed : Bool :=
  let x : Bool := free; let p : Bool × Bool := free
  ((true =:= p.1) &> ((p.2 =:= p.1) &> ((x =:= p.2) &> (match x with | true => true | false => false))))

/-- **Incompatible bindings** of one place: `p.1` is `true` and `false`. The other branch is live. -/
@[logic] def incompatible : Bool :=
  let c : Bool := free; let p : Bool × Bool := free
  match c with
  | true => ((p.1 =:= true) &> ((p.1 =:= false) &> true))
  | false => ((p.2 =:= true) &> false)

/-- **A bit that a match has read**: in the branches its value takes its place. So `x =:= false` is an equality of two known
bits. It takes a label, and so does the equality behind it, which nothing can reach. -/
@[logic] def seen : Bool :=
  let x : Bool := free; let y : Bool := free; let z : Bool := free
  match x with
  | false => ((x =:= true) &> ((y =:= z) &> true))
  | true => ((x =:= true) &> ((z =:= y) &> (x &> (match x with | true => ((y =:= x) &> true) | false => ((y =:= z) &> false)))))

/-- **A shared place under names**, and a pair that is opened twice. -/
@[logic] def named : Bool :=
  let p : Bool × Bool := free; let q : Bool × Bool := free
  let a : Bool := p.1
  ((a =:= q.2) &> (match q with
    | (c, d) => ((c =:= a) &> (match q with | (e, f) => ((e =:= f) &> (match d with | true => true | false => false))))))

/-- **An equality of a place with itself** under two names, matches on the bits of an opened pair, `failed`, a pair that is
built, and a name between two unknowns. -/
@[logic] def built : Bool :=
  let p : Bool × Bool := free; let a : Bool := p.2; let x : Bool := free
  match p with
  | (c, d) => ((a =:= d) &> (match c with
    | true => (let r : Bool × Bool := (x, c); ((r.2 =:= a) &> (match r with | (e, f) => ((f =:= true) &> (e &> true)))))
    | false => (match x with | true => failed | false => ((c =:= a) &> x))))

/-- **Bits of a pair that nobody reads**: the first one, the second one, and both. The generator leaves them out of its matches. -/
@[logic] def unread : Bool :=
  let p : Bool × Bool := free; let q : Bool × Bool := free; let r : Bool × Bool := free; let x : Bool := free
  match p with
  | (a, _) => ((a =:= x) &> (match q with
    | (_, d) => ((d =:= x) &> (match r with | (_, _) => (match x with | true => true | false => false)))))

/-! ### Outside the fragment -/

/-- **A match on a bit right below the match on its pair.** The generator makes one match of the two, which needs fuel 2. -/
@[logic] def joined : Bool := let p : Bool × Bool := free
  match p with | (c, _d) => (match c with | true => true | false => false)
/-- An equality of known bits, and no unknown bit. -/
@[logic] def noBit : Bool := let p : Bool × Bool := free; ((true =:= true) &> ((p.1 =:= true) &> true))

/-- The answer is an unknown bit. -/
@[logic] def openAnswer : Bool := let p : Bool × Bool := free; ((p.1 =:= true) &> p.2)
/-- A choice. -/
@[logic] def choosing : Bool := let x : Bool := free; ((x =:= true) &> (true <|> false))
/-- An unknown that is drawn below an equality. -/
@[logic] def late : Bool :=
  let x : Bool := free; ((x =:= true) &> (let y : Bool := free; (match y with | true => true | false => false)))
/-- Another definition. -/
@[logic] def flip (x : Bool) : Bool := match x with | true => false | false => true
@[logic] def calling : Bool := let x : Bool := free; (match flip x with | true => true | false => false)
/-- An unknown of another type. -/
@[logic] def other : Bool := let _o : Bool × (Bool × Bool) := free; let x : Bool := free
  (match x with | true => true | false => false)

end Cleap.Tests.REP166Queries
