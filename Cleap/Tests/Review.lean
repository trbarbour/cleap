import Cleap.Tests.Shapes

/-!
# Cleap.Tests.Review: regressions found in review of the step 3y pull request

Each section pins one defect the review found, with a test that failed before its fix.

* R1 (D3): a suspended sibling call used below a second nested pattern is forwarded to the
  deeper auxiliary.
* R2 (D27): an under-application of a definition whose first lambda group returns a function
  abstracts only that group's missing parameters.
* R3: implicit value parameters are passed to the lifted function; a definition whose body is a
  bare variable is lifted.
* R4 (D6): a plain declaration that later takes a logic definition's public name keeps its
  meaning.
* R5 (D11): a call with more arguments than the callee's first lambda group makes the caller
  take a supply.
* R6: an under-applied constructor passes its implicit fields to the lifted constructor.
-/

namespace Cleap.Tests.Review

open Cleap.Tests Cleap.Tests.Sharing Cleap.Tests.Shapes

local notation "e" => Cleap.Lifted.embed

/-! ## R1: inherited suspensions -/

@[logic] def deep : T → N
  | .leaf => .zero
  | .node .leaf r => .succ (deep r)
  | .node (.node .leaf c) r => add (deep c) (deep r)
  | .node (.node (.node a b) c) r => add (add (deep a) (deep b)) (add (deep c) (deep r))

def t3 : T :=
  .node (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf)) (.node .leaf (.node .leaf .leaf))

example : LogicSkel.Cleap.Tests.Review.deep t3 = n 4 := by decide
example : deep.L 8 (e t3) = e (LogicSkel.Cleap.Tests.Review.deep t3) := rfl
example : deep.L 8 (e t1) = e (LogicSkel.Cleap.Tests.Review.deep t1) := rfl
example : deep.L 8 (e t2) = e (LogicSkel.Cleap.Tests.Review.deep t2) := rfl

/-- The deeper auxiliary takes the suspension `rec` made for the shallower one. -/
@[logic] def deepCoin : T → N
  | .leaf => coin
  | .node .leaf r => deepCoin r
  | .node (.node .leaf _) r => deepCoin r
  | .node (.node (.node a _) _) r => add (deepCoin r) (deepCoin a)
@[logic] def deepCoinRun : N := deepCoin (.node (.node (.node .leaf .leaf) .leaf) .leaf)
#guard answersAre (deepCoinRun.L 8 []) [n 0, n 1, n 1, n 2]

/-! ## R2: an under-application stops at the first lambda group

`h` (from `Sharing`) is `fun _ => let y := coin; fun z => add y z`: its first group has one
parameter. Applying `f := h` to `.zero` once, then the result twice, shares `y`. -/

@[logic] def r2 : N × N := let f := h; let g := f .zero; (g .zero, g .zero)
#guard answersAre (r2.L 4 []) [(n 0, n 0), (n 1, n 1)]
@[logic] def r2b : N × N := let f := h; (f .zero .zero, f .zero .zero)
#guard answersAre (r2b.L 4 []) [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]

/-! ## R3: implicit value parameters, and a body that is a variable -/

@[logic] def pick {x : N} (_y : N) : N := x
@[logic] def usePick : N := pick (x := .succ .zero) .zero
#guard answersAre (usePick.L 4) [n 1]
@[logic] def usePickPartial : N := let p := pick (x := .succ .zero); p .zero
#guard answersAre (usePickPartial.L 4 []) [n 1]

@[logic] def first (x : N) (_y : N) : N := x
@[logic] def useFirst : N := first coin .zero
#guard answersAre (useFirst.L 4 []) [n 0, n 1]

/-! ## R4: renaming only what was stubbed

The plain `sf` declared after the logic `sf` takes its public name, and `sg` refers to it: the
generator must not replace it with the logic `sf`'s skeleton. The plain `sf` has no tier
declaration, so it is rigid, and the error names it. -/

@[logic] def sf : N := .zero
def sf : N := .succ .zero
example : sf = n 1 := rfl
/--
error: logic: `Cleap.Tests.Review.sf` is tier 2 (rigid): it has no tier declaration, so logic code uses it rigidly, and rigid lifts are not connected yet (step 3i)
-/
#guard_msgs in @[logic] def sg : N := sf

/-! ## R5: oversaturated calls need a supply -/

@[logic] def ff (x : N) : N → N := let y := x; fun _ => y
@[logic] def gg : N := ff .zero .zero
#guard answersAre (gg.L 4 []) [n 0]
@[logic] def gg2 : N := ff coin .zero
#guard answersAre (gg2.L 4 []) [n 0, n 1]

/-! ## R6: implicit constructor fields in an under-application -/

inductive Box where
  | mk {x : N} (y : N)
  deriving Lifted

@[logic] def unbox : Box → N
  | @Box.mk x _ => x
@[logic] def r6 : N := let f := Box.mk (x := coin); unbox (f .zero)
#guard answersAre (r6.L 4 []) [n 0, n 1]
@[logic] def r6full : N := unbox (Box.mk (x := coin) .zero)
#guard answersAre (r6full.L 4 []) [n 0, n 1]

end Cleap.Tests.Review
