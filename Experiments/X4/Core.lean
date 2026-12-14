import Experiments.Meta.Tier
import Experiments.X3.Types

/-!
# X4, source 2: lifting existing definitions from Lean core (D8, D20, Q4)

`attribute [logic]` on core definitions, with the same case-tree lifter as for skeletons. The source
is the pre-definition Lean keeps for structural recursion (`Structural.eqnInfoExt`, with the
matchers and direct recursive calls, before `brecOn` compilation), so `brecOn` never has to be
read back. Universe-polymorphic definitions are lifted at `Type` (levels set to zero). The
`@[csimp]` implementations (`List.appendTR` and others) are never seen: the definition is
lifted, not its implementation.

`Nat` is lifted as the unary inductive it is; the design uses a native representation for
numbers instead (D9), so this is only to exercise the case trees of `take`, `drop` and
`Nat.add`.
-/

open Exp

attribute [logic] Nat

attribute [logic] List.append
attribute [logic] List.take
attribute [logic] List.drop
attribute [logic] List.foldl
attribute [logic] List.map
attribute [logic] List.filter
attribute [logic] List.replicate
attribute [logic] Nat.add
-- `List.zip` is `List.zipWith Prod.mk`, not recursive itself: its lift needs `zipWith`'s.
attribute [logic] List.zipWith
attribute [logic] List.zip
-- `List.reverse` is `reverseAux as []`: lift the auxiliary first.
attribute [logic] List.reverseAux
attribute [logic] List.reverse

/-! ## What fails, and why -/

-- `length` uses `+ 1`: a literal and an `HAdd` instance, neither of which has a lift. The
-- compiler's intermediate form has `Nat.add` and a literal instead (see `X4.IR`).
/-- error: lift: no lift for `OfNat.ofNat` (use `attribute [logic] OfNat.ofNat`, or tier 2 when it exists) -/
#guard_msgs in
attribute [logic] List.length

-- A definition whose dependency has no lift names the missing function.
def lengthOf (xs : List Bool) : Nat := xs.length
/-- error: lift: no lift for `List.length` (use `attribute [logic] List.length`, or tier 2 when it exists) -/
#guard_msgs in
attribute [logic] lengthOf

-- `unzip` matches the head against a pair and recurses on the tail inside a `match` on the
-- recursive call's result. It lifts once the planner counts calls hidden in scrutinees: an
-- earlier version flattened the pair pattern into an auxiliary, and Lean then rejected the
-- recursion (`unzip t` is not below the head).
attribute [logic] List.unzip

namespace X4Core

local notation "eB" => Bool.L.embed
local notation "eNat" => Nat.L.embed

/-! ## Sanity checks against the original functions -/

example : List.append.L 3 (List.L.embed eB [true]) (List.L.embed eB [false, true]) =
    List.L.embed eB ([true] ++ [false, true]) := rfl
example : List.take.L 3 (eNat 2) (List.L.embed eB [true, false, true]) =
    List.L.embed eB ([true, false, true].take 2) := rfl
example : List.drop.L 3 (eNat 2) (List.L.embed eB [true, false, true]) =
    List.L.embed eB ([true, false, true].drop 2) := rfl
example : List.foldl.L 3 [] (fun _ a b => Nat.add.L 3 a b) (eNat 0) (List.L.embed eNat [1, 2, 3]) =
    eNat ([1, 2, 3].foldl Nat.add 0) := rfl
example : List.map.L 3 [] (fun _ b => List.L.cons b .nil) (List.L.embed eB [true, false]) =
    List.L.embed (List.L.embed eB) ([true, false].map ([·])) := rfl
example : List.zip.L 3 [] (List.L.embed eNat [1, 2]) (List.L.embed eB [true, false, true]) =
    List.L.embed (Prod.L.embed eNat eB) (List.zip [1, 2] [true, false, true]) := rfl
example : List.reverse.L 3 (List.L.embed eB [true, false, false]) =
    List.L.embed eB [true, false, false].reverse := rfl
example : List.replicate.L 3 (eNat 2) (eB true) = List.L.embed eB (List.replicate 2 true) := rfl
example : List.unzip.L 3 (List.L.embed (Prod.L.embed eNat eB) [(1, true), (2, false)]) =
    Prod.L.embed (List.L.embed eNat) (List.L.embed eB) (List.unzip [(1, true), (2, false)]) := rfl
example : List.filter.L 3 [] (fun _ b => b) (List.L.embed eB [true, false, true]) =
    List.L.embed eB ([true, false, true].filter id) := rfl

-- Pull-tabbing and narrowing, as for skeletons.
example (i : ID) : (List.take.L 3 (eNat 1) (choice2 i (fun _ => .nil) (fun _ => List.L.embed eB [true]))).branch 1 =
    List.L.embed eB [true] := rfl
example (i : ID) : (List.append.L 1 (NonDet.hole i : List.L Bool.L) .nil).choice? = some (i, [0, 2]) := rfl

/-! ## Signatures: function arguments take a supply (D27) -/

/--
info: @List.zipWith.L : {α β γ : Type} →
  [NonDet α] → [NonDet β] → [NonDet γ] → Nat → Supply → (Supply → α → β → γ) → List.L α → List.L β → List.L γ
-/
#guard_msgs in
#check @List.zipWith.L

-- `zip` itself creates no choice, but passes a function to `zipWith`, which applies it with a
-- supply; so `zip` takes a supply too.
/-- info: @List.zip.L : {α β : Type} → [NonDet α] → [NonDet β] → Nat → Supply → List.L α → List.L β → List.L (Prod.L α β) -/
#guard_msgs in
#check @List.zip.L

end X4Core
