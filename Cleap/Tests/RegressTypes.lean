import Cleap.Tests.Basic
open Cleap.Std (N)

/-!
# Cleap.Tests.RegressTypes: the X3 types through `deriving Lifted` (TASK-3y Y5)

Every type that step 3x's X3 accepted is generated again through the new surface, with the
same checks: signatures, the arities on `narrow`'s choice, the argument holes it builds (now
`ID.arg t i`, as `KicsLean.Core`'s hand-written `narrow`), and `embed` on ground values, which
is now structural and computable (`#guard` evaluates it). Peano `N` is derived in `Cleap.Std.Peano`,
`Bool` in `Cleap.Std.Bool`, `Prod` in `Cleap.Std.ProdCore`, and `List` and `Option` in
`Cleap.Tests.Basic`.
-/

namespace Cleap.Tests.RegressTypes

open Cleap.Tests

inductive Color where
  | red
  | green
  | blue
  deriving Lifted

/-- Nested through `List`. -/
inductive Tree where
  | node (label : N) (kids : List Tree)
  deriving Lifted

mutual
inductive Ev where
  | zero
  | succ (o : Od)
inductive Od where
  | succ (e : Ev)
end
deriving instance Lifted for Ev

structure Pt where
  x : N
  y : N
  deriving Lifted

/-! ## Signatures

A polymorphic lifted type needs nothing for its `NonDet` instance; `narrow` needs
`[NonDet α]` for each parameter, to build element holes. -/

/-- info: List.L.instNonDet {α : Type} : KicsLean.NonDet (List.L α) -/
#guard_msgs in #check List.L.instNonDet
/--
info: @List.L.narrow : {α : Type} → [KicsLean.NonDet α] → {β : Type} → [KicsLean.NonDet β] → KicsLean.ID → (List.L α → β) → β
-/
#guard_msgs in #check @List.L.narrow
/-- info: @List.L.embed : {α α' : Type} → (α → α') → List α → List.L α' -/
#guard_msgs in #check @List.L.embed

-- The nested type: its `List` field becomes `List.L Tree.L`.
/--
info: inductive Cleap.Tests.RegressTypes.Tree.L : Type
number of parameters: 0
constructors:
Cleap.Tests.RegressTypes.Tree.L.node : N.L → List.L Tree.L → Tree.L
Cleap.Tests.RegressTypes.Tree.L.choice : KicsLean.ID → List Nat → (Nat → Tree.L) → Tree.L
Cleap.Tests.RegressTypes.Tree.L.fail : Tree.L
Cleap.Tests.RegressTypes.Tree.L.hole : KicsLean.ID → Tree.L
Cleap.Tests.RegressTypes.Tree.L.guard : KicsLean.ID → KicsLean.Constraint → Tree.L → Tree.L
Cleap.Tests.RegressTypes.Tree.L.cut : Tree.L
-/
#guard_msgs in #print Tree.L

/-! ## `narrow`: arities, and argument holes owned by the variable (D2, D11) -/

section
variable (i : KicsLean.ID)
example : (Bool.L.narrow i (id : Bool.L → Bool.L)).choice? = some (i, [0, 0]) := rfl
example : (N.L.narrow i (id : N.L → N.L)).choice? = some (i, [0, 1]) := rfl
example : (Color.L.narrow i (id : Color.L → Color.L)).choice? = some (i, [0, 0, 0]) := rfl
example : (Option.L.narrow i (id : Option.L N.L → Option.L N.L)).choice? = some (i, [0, 1]) := rfl
example : (Prod.L.narrow i (id : Prod.L N.L Bool.L → Prod.L N.L Bool.L)).choice? =
    some (i, [2]) := rfl
example : (Pt.L.narrow i (id : Pt.L → Pt.L)).choice? = some (i, [2]) := rfl
example : (Tree.L.narrow i (id : Tree.L → Tree.L)).choice? = some (i, [2]) := rfl
example : (Ev.L.narrow i (id : Ev.L → Ev.L)).choice? = some (i, [0, 1]) := rfl
example : (Od.L.narrow i (id : Od.L → Od.L)).choice? = some (i, [1]) := rfl

example : (N.L.narrow i (id : N.L → N.L)).branch 1 = .succ (.hole (.arg 0 i)) := rfl
example : (List.L.narrow i (id : List.L Bool.L → List.L Bool.L)).branch 1 =
    .cons (.hole (.arg 0 i)) (.hole (.arg 1 i)) := rfl
example : (Tree.L.narrow i (id : Tree.L → Tree.L)).branch 0 =
    .node (.hole (.arg 0 i)) (.hole (.arg 1 i)) := rfl
-- An index past the arities fails.
example : (N.L.narrow i (id : N.L → N.L)).branch 2 = .fail := rfl
end

/-! ## `embed` on ground values: structural and computable -/

local notation "e" => Cleap.Lifted.embed

example : e [true, false] = List.L.cons Bool.L.true (.cons .false .nil) := rfl
example : e (Tree.node .zero [.node (.succ .zero) []]) =
    Tree.L.node .zero (.cons (.node (.succ .zero) .nil) .nil) := rfl
example : e (Ev.succ (.succ .zero)) = Ev.L.succ (.succ .zero) := rfl
example : e (Pt.mk .zero (.succ .zero)) = Pt.L.mk .zero (.succ .zero) := rfl
example : e (N.zero, true) = Prod.L.mk N.L.zero Bool.L.true := rfl
-- Computable: evaluated by the compiler, not only by the kernel.
#guard (e (Tree.node .zero [.node (.succ .zero) []]) |>.choice?).isNone

/-! ## Q5: `SizeOf` of the nested lifted type is generated with nothing turned off -/

/-- info: Cleap.Tests.RegressTypes.Tree.L._sizeOf_1 (t : Tree.L) : Nat -/
#guard_msgs in #check Tree.L._sizeOf_1

/-! ## Rejected inputs (intended restrictions) -/

inductive Fn where
  | mk (f : N → Fn)

inductive Clash where
  | fail

inductive Vec : N → Type where
  | nil : Vec .zero

inductive HasNat where
  | mk (n : Nat)

end Cleap.Tests.RegressTypes

/--
error: logic: function-typed fields are not supported: ∀ (a : N), Cleap.Tests.RegressTypes.Fn
-/
#guard_msgs in deriving instance Lifted for Cleap.Tests.RegressTypes.Fn

/--
error: logic: constructor Cleap.Tests.RegressTypes.Clash.fail clashes with an extra constructor of the lifted type
-/
#guard_msgs in deriving instance Lifted for Cleap.Tests.RegressTypes.Clash

/-- error: logic: indexed families are not supported here (D26) -/
#guard_msgs in deriving instance Lifted for Cleap.Tests.RegressTypes.Vec

/-- error: logic: type `Nat` has no lifted type yet (use `deriving instance Lifted for Nat`) -/
#guard_msgs in deriving instance Lifted for Cleap.Tests.RegressTypes.HasNat
