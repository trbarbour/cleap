import Cleap.Tests.Sharing
open Cleap.Std (N)

/-!
# Cleap.Tests.Shapes: recursion shapes and the suspended-sibling case (TASK-3y Y4; D3)

Each function is accepted as structural (the audit in `Cleap.Tests.Audit` checks every
generated declaration mechanically) and agrees with `embed` of the original on ground
arguments, by kernel reduction (`rfl`).

* `half`: a nested pattern whose recursion stays on its own sub-fields: flattened.
* `List.unzip`: the pair pattern of the head, with `unzip t` in a `match` scrutinee: flattened
  with the sibling call `unzip t` suspended.
* `mixed` (REVIEW-2C-3X 1.5): the left subtree's pattern recurses on its own sub-fields and on
  the right sibling: flattened with `mixed r` suspended.
* `mixedScrut`: as `mixed`, with the sibling call inside a `match` scrutinee.
-/

namespace Cleap.Tests.Shapes

open Cleap.Tests Cleap.Tests.Sharing

inductive T where
  | leaf
  | node (l r : T)
  deriving Lifted

@[logic] def half : N → N
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ m) => .succ (half m)

@[logic] def mixed : T → N
  | .leaf => .zero
  | .node .leaf r => .succ (mixed r)
  | .node (.node a b) r => add (add (mixed a) (mixed b)) (mixed r)

@[logic] def mixedScrut : T → N
  | .leaf => .zero
  | .node .leaf r => .succ (mixedScrut r)
  | .node (.node a b) r => match mixedScrut r with
    | .zero => mixedScrut a
    | .succ _ => .succ (mixedScrut b)

attribute [logic_narrowing] List.unzip

/-- A logic definition with the shape of `List.unzip`. -/
@[logic] def unzip {α β : Type} : List (α × β) → List α × List β
  | [] => ([], [])
  | (a, b) :: t => match unzip t with
    | (al, bl) => (a :: al, b :: bl)

/-! ## The plans: auxiliaries, and the suspended sibling calls

`mixed`'s auxiliary takes one suspension per occurrence of `mixed r` (one in each branch of the
left subtree's match). -/

/--
info: Cleap.Tests.Shapes.mixed.A1.G :
  (T.L → N.L) → ((Unit → N.L) → (Unit → N.L) → T.L → N.L) → Nat → (rec rec_1 : Unit → N.L) → T.L → N.L
-/
#guard_msgs in #check mixed.A1.G
/--
info: Cleap.Tests.Shapes.mixedScrut.A1.G :
  (T.L → N.L) → ((Unit → N.L) → (Unit → N.L) → T.L → N.L) → Nat → (rec rec_1 : Unit → N.L) → T.L → N.L
-/
#guard_msgs in #check mixedScrut.A1.G
/-- info: Cleap.Tests.Shapes.half.A1.G : (N.L → N.L) → (N.L → N.L) → Nat → N.L → N.L -/
#guard_msgs in #check half.A1.G
/--
info: @List.unzip.A1.G : {α β : Type} →
  [KicsLean.NonDet α] →
    [KicsLean.NonDet β] →
      (List.L (Prod.L α β) → Prod.L (List.L α) (List.L β)) →
        ((Unit → Prod.L (List.L α) (List.L β)) → Prod.L α β → Prod.L (List.L α) (List.L β)) →
          Nat → (Unit → Prod.L (List.L α) (List.L β)) → Prod.L α β → Prod.L (List.L α) (List.L β)
-/
#guard_msgs in #check @List.unzip.A1.G

/-! ## Agreement with the originals on ground arguments -/

local notation "e" => Cleap.Lifted.embed

def t1 : T := .node (.node .leaf (.node .leaf .leaf)) (.node (.node .leaf .leaf) .leaf)
def t2 : T := .node (.node (.node .leaf .leaf) .leaf) (.node .leaf (.node (.node .leaf .leaf) .leaf))

example : half.L 4 (e (n 5)) = e (LogicSkel.Cleap.Tests.Shapes.half (n 5)) := rfl
example : half.L 4 (e (n 6)) = e (n 3) := rfl
example : mixed.L 8 (e t1) = e (LogicSkel.Cleap.Tests.Shapes.mixed t1) := rfl
example : mixed.L 8 (e t2) = e (LogicSkel.Cleap.Tests.Shapes.mixed t2) := rfl
example : mixedScrut.L 8 (e t1) = e (LogicSkel.Cleap.Tests.Shapes.mixedScrut t1) := rfl
example : mixedScrut.L 8 (e t2) = e (LogicSkel.Cleap.Tests.Shapes.mixedScrut t2) := rfl
example : List.unzip.L 4 (e [(n 1, true), (n 2, false)]) = e (List.unzip [(n 1, true), (n 2, false)]) := rfl
example : unzip.L 4 (e [(n 1, true), (n 2, false)]) =
    e (LogicSkel.Cleap.Tests.Shapes.unzip [(n 1, true), (n 2, false)]) := rfl

-- The originals compute what they should, so the agreement above is not vacuous.
example : LogicSkel.Cleap.Tests.Shapes.mixed t1 = n 1 := by decide
example : LogicSkel.Cleap.Tests.Shapes.mixed t2 = n 2 := by decide
example : LogicSkel.Cleap.Tests.Shapes.mixedScrut t2 = n 1 := by decide

/-! ## Each occurrence of a sibling call is its own call

`tw r` occurs twice below the nested pattern. Each occurrence is suspended separately, with its
own supply site, so the two calls make independent choices, as in the source: three coins in
all. Merging the two occurrences into one suspension would give `2·c₁ + c₂`, that is 0, 1, 2, 3
once each. -/

@[logic] def tw : T → N
  | .leaf => coin
  | .node .leaf r => tw r
  | .node (.node a _) r => add (tw r) (add (tw r) (tw a))
@[logic] def twLeaf : N := tw (.node (.node .leaf .leaf) .leaf)
#guard answersAre (twLeaf.L 8 []) [n 0, n 1, n 1, n 1, n 2, n 2, n 2, n 3]

/-! ## A sibling call that is shared: one call, used twice through a `let` -/

@[logic] def tw2 : T → N
  | .leaf => coin
  | .node .leaf r => tw2 r
  | .node (.node a _) r => let x := tw2 r; add x (add x (tw2 a))
@[logic] def tw2Leaf : N := tw2 (.node (.node .leaf .leaf) .leaf)
#guard answersAre (tw2Leaf.L 8 []) [n 0, n 1, n 2, n 3]

end Cleap.Tests.Shapes
