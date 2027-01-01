import Cleap
import Cleap.Std.Bool
import Cleap.Std.Peano
import Cleap.Tests.REP178Queries

/-!
# Cleap.Tests.REP211Queries: recursive definitions that draw pairs (step REP211)

doc/TASK-LEAN-AFTER-1635.md, "REP211". Only queries. `Cleap/Tests/REP211Client.lean` imports them and reads them.
-/

namespace Cleap.Tests.REP211Queries

open Cleap.Std (N)
open Cleap.Tests.REP178Queries

/-- The components of a pair, and whether the first one is `false`. -/
@[logic] def first (p : Bool × Bool) : Bool := match p with | (c, _) => c
@[logic] def last (p : Bool × Bool) : Bool := match p with | (_, d) => d
@[logic] def notFirst (p : Bool × Bool) : Bool := match p with | (c, _) => (match c with | true => false | false => true)

/-- **One component is never used**, or the whole pair. -/
@[logic] def onlyFirst (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let p : Bool × Bool := free; (first p &> onlyFirst k b)
@[logic] def onlyLast (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let p : Bool × Bool := free; (last p &> onlyLast k b)
@[logic] def idlePair (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let _p : Bool × Bool := free; let x : Bool := free; (x &> idlePair k b)
/-- The draws in the other order. -/
@[logic] def idleLast (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let x : Bool := free; let _p : Bool × Bool := free; (x &> idleLast k b)

/-- **The same component twice, from one pair.** It can't be `true` and `false`. -/
@[logic] def clashing (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let p : Bool × Bool := free; (first p &> notFirst p &> clashing k b)
/-- From two pairs it can. -/
@[logic] def twoPairs (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let p : Bool × Bool := free; let q : Bool × Bool := free; (first p &> notFirst q &> twoPairs k b)
/-- Both components of one pair, by two calls. -/
@[logic] def bothOf (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let p : Bool × Bool := free; (first p &> last p &> bothOf k b)

/-- **An unknown pair in a pair**, drawn whole, and one that is written out with an unknown pair in it. -/
@[logic] def nestedPair (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let p : (Bool × Bool) × Bool := free; (threefold p &> nestedPair k b)
@[logic] def halfKnown (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let q : Bool × Bool := free; (threefold (q, b) &> halfKnown k b)

/-! ### Outside the fragment -/

/-- The definition itself matches on its pair. -/
@[logic] def opensItself (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let p : Bool × Bool := free; ((match p with | (c, _) => c) &> opensItself k b)
/-- A pair with a name that isn't an unknown. -/
@[logic] def namedPair (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let x : Bool := free; let p : Bool × Bool := (x, b); (first p &> namedPair k b)

end Cleap.Tests.REP211Queries
