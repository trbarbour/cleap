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
* R7 (D6, D20): tier queries and tier attributes on a plain declaration that took a logic
  definition's public name act on the plain declaration.
* R8: a type parameter that only the body mentions is rejected with a message, since calls of
  the lifted function infer type arguments from the signature.
* R9: a marked `mutual` block of independent definitions lifts every member.
* R10: a flattened auxiliary that doesn't mention a type parameter of its group is called with
  it, by name.
* R11: a marked `mutual` block whose members call each other without a cycle is lifted callees
  first.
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

/-! ## R7: tiers of a plain declaration at a logic definition's public name -/

@[logic] def tf : N := .zero
def tf : N := .succ .zero
attribute [logic_rigid] tf
/-- info: Cleap.Tests.Review.tf: tier 2 (rigid) -/
#guard_msgs in #logic_tier tf

/-! ## R8: type parameters only in the body -/

/--
error: logic: type parameter `α` of `Cleap.Tests.Review.phantom` occurs only in its body, so calls of the lifted function could not infer it; mention it in the signature
-/
#guard_msgs in @[logic] def phantom {α : Type} : N := let _xs : List α := []; .zero

/-! ## R9: a `mutual` block of independent definitions -/

mutual
@[logic] def ma : N := .zero
@[logic] def mb : N := .succ .zero
end
@[logic] def useMb : N := add ma mb
#guard answersAre (useMb.L 4) [n 1]

/-! ## R10: type parameters an auxiliary doesn't mention -/

@[logic] def ftp {α : Type} (_x : α) : N → N
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ k) => k
@[logic] def useFtp : N := ftp (α := N) .zero (.succ (.succ (.succ .zero)))
#guard answersAre (useFtp.L 4) [n 1]
@[logic] def useFtpCoin : N := ftp (α := N) .zero (.succ (.succ coin))
#guard answersAre (useFtpCoin.L 4 []) [n 0, n 1]

/-! ## R11: a `mutual` block lifted in dependency order -/

mutual
@[logic] def da : N := .succ db
@[logic] def db : N := dc
@[logic] def dc : N := .zero
end
#guard answersAre (da.L 4) [n 1]

end Cleap.Tests.Review
