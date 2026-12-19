import Cleap.Meta.PairGen
import Cleap.Std.Prod

/-!
# Cleap.Bridge.S10Surface: what the surface reads of a projection in an atom (step S10, I7)

doc/TASK-S10.md I7. The surface does not read a projection of an unopened pair in an atom today,
so the term of Z5 is built through the lift by hand (`Cleap.Bridge.S10Tests.z5`). Pinned here:

* `i7_fst`: `atom!(m ≤ p.1)` with `p : N × N` is refused by `@[logic]`: `Prod.fst` is a rigid
  (tier 2) call, and `N × N` is not connected to the runtime (J1);
* `i7_match`: a match on the pair reads its fields, but it narrows the pair (its fields are then in
  scope: not a projection), and legality declines products (`Prod.L` has no legality predicate),
  so neither the match site nor a query calling it has generated legality.
-/

open Cleap.Tests (N)
open Cleap.Tests.N

namespace Cleap.Bridge.S10Surface

/--
error: logic: `Prod.fst` is called rigidly (tier 2), but an argument type is not connected to the runtime (J1):
  N × N
-/
#guard_msgs (error) in
@[logic] def i7_fst (n : N) : N :=
  let p : N × N := free
  match n with
  | .zero => N.zero
  | .succ m => atom!(m ≤ p.1) &> m

@[logic] def i7_match (n : N) (p : N × N) : N :=
  match n with
  | .zero => N.zero
  | .succ m => match p with
    | (a, _) => atom!(m ≤ a) &> m

/-- info: i7_match: not legal: it calls `Cleap.Bridge.S10Surface.i7_match.M1.L`, which has no legality proof -/
#guard_msgs in #logic_legal i7_match

@[logic] def i7_matchQ : N := let n : N := free; let p : N × N := free; i7_match n p

/-- info: i7_matchQ: not legal: products are declined: `Prod.L` has no legality predicate -/
#guard_msgs in #logic_legal i7_matchQ

end Cleap.Bridge.S10Surface
