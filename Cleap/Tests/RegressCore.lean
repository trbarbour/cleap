import Cleap.Tests.Basic

/-!
# Cleap.Tests.RegressCore: the X4 core definitions through `logic_narrowing` (TASK-3y Y5)

`attribute [logic_narrowing]` on Lean core definitions, with the same case-tree lifter as for
logic definitions. `Nat` is lifted as the unary inductive it is, only to exercise the case
trees of `take`, `drop` and `Nat.add`; the design uses a native representation for numbers
(D9).
-/

deriving instance Lifted for Nat

attribute [logic_narrowing] List.append
attribute [logic_narrowing] List.take
attribute [logic_narrowing] List.drop
attribute [logic_narrowing] List.foldl
attribute [logic_narrowing] List.map
attribute [logic_narrowing] List.filter
attribute [logic_narrowing] List.replicate
attribute [logic_narrowing] Nat.add
-- `List.zip` is `List.zipWith Prod.mk`, not recursive itself: its lift needs `zipWith`'s.
attribute [logic_narrowing] List.zipWith
attribute [logic_narrowing] List.zip
-- `List.reverse` is `reverseAux as []`: lift the auxiliary first.
attribute [logic_narrowing] List.reverseAux
attribute [logic_narrowing] List.reverse
-- `List.unzip` is lifted in `Cleap.Tests.Shapes` (Y4).

namespace Cleap.Tests.RegressCore

open Cleap.Tests

/-! ## What fails, and why

`length` uses `+ 1`: a literal and an `HAdd` instance, neither of which has a lift (D9). -/

/--
error: logic: the tier 1 derivation of `List.length` failed, so no tier is recorded: logic: `OfNat.ofNat` is tier 2 (rigid): it has no tier declaration, so logic code uses it rigidly, and rigid lifts are not connected yet (step 3i)
-/
#guard_msgs in
attribute [logic_narrowing] List.length

-- A definition whose dependency has no lift names the missing function.
def lengthOf (xs : List Bool) : Nat := xs.length
/--
error: logic: the tier 1 derivation of `Cleap.Tests.RegressCore.lengthOf` failed, so no tier is recorded: logic: `List.length` is tier 2 (rigid): it has no tier declaration, so logic code uses it rigidly, and rigid lifts are not connected yet (step 3i)
-/
#guard_msgs in
attribute [logic_narrowing] lengthOf

/-! ## Sanity checks against the original functions -/

local notation "e" => Cleap.Lifted.embed

example : List.append.L 3 (e [true]) (e [false, true]) = e ([true] ++ [false, true]) := rfl
example : List.take.L 3 (e 2) (e [true, false, true]) = e ([true, false, true].take 2) := rfl
example : List.drop.L 3 (e 2) (e [true, false, true]) = e ([true, false, true].drop 2) := rfl
example : List.foldl.L 3 [] (fun _ a _ b => Nat.add.L 3 a b) (e 0) (e [1, 2, 3]) =
    e ([1, 2, 3].foldl Nat.add 0) := rfl
example : List.map.L 3 [] (fun _ b => List.L.cons b .nil) (e [true, false]) =
    e ([true, false].map ([·])) := rfl
example : List.zip.L 3 [] (e [1, 2]) (e [true, false, true]) =
    e (List.zip [1, 2] [true, false, true]) := rfl
example : List.reverse.L 3 (e [true, false, false]) = e [true, false, false].reverse := rfl
example : List.replicate.L 3 (e 2) (e true) = e (List.replicate 2 true) := rfl
example : List.filter.L 3 [] (fun _ b => b) (e [true, false, true]) =
    e ([true, false, true].filter id) := rfl

-- Pull-tabbing and narrowing, as for logic definitions.
example (i : KicsLean.ID) :
    (List.take.L 3 (e 1) (choice2 i (fun _ => .nil) (fun _ => e [true]))).branch 1 = e [true] := rfl
example (i : KicsLean.ID) :
    (List.append.L 1 (KicsLean.NonDet.hole i : List.L Bool.L) .nil).choice? = some (i, [0, 2]) := rfl

/-! ## Signatures: a function argument takes a supply (D27) -/

/--
info: @List.zipWith.L : {α β γ : Type} →
  [KicsLean.NonDet α] →
    [KicsLean.NonDet β] →
      [KicsLean.NonDet γ] →
        Nat → KicsLean.Supply → (KicsLean.Supply → α → KicsLean.Supply → β → γ) → List.L α → List.L β → List.L γ
-/
#guard_msgs in
#check @List.zipWith.L

-- `zip` itself creates no choice, but passes a function to `zipWith`, which applies it with a
-- supply; so `zip` takes a supply too.
/--
info: @List.zip.L : {α β : Type} →
  [KicsLean.NonDet α] → [KicsLean.NonDet β] → Nat → KicsLean.Supply → List.L α → List.L β → List.L (Prod.L α β)
-/
#guard_msgs in
#check @List.zip.L

end Cleap.Tests.RegressCore
