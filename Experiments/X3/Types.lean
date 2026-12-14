import Experiments.Meta.LiftType

/-!
# X3: generated lifted types (D2, Q5)

`attribute [logic] T` on the types the brief lists. Checks: the generated signatures, the arities on
`narrow`'s choice, the argument holes it builds, `embed` on ground values (all by `rfl` or
`decide`, so by kernel reduction), and the cases the generator rejects.
-/

open Exp

namespace X3

inductive N where
  | zero
  | succ (n : N)

inductive Color where
  | red
  | green
  | blue

/-- Nested through `List`. -/
inductive Tree where
  | node (label : N) (kids : List Tree)

mutual
inductive Ev where
  | zero
  | succ (o : Od)
inductive Od where
  | succ (e : Ev)
end

structure Pt where
  x : N
  y : N

end X3

attribute [logic] Bool
attribute [logic] X3.N
attribute [logic] List
attribute [logic] Prod
attribute [logic] X3.Color
attribute [logic] Option
attribute [logic] X3.Tree
attribute [logic] X3.Ev
attribute [logic] X3.Pt

namespace X3

/-! ## Signatures

A polymorphic lifted type needs nothing for its `NonDet` instance; `narrow` needs
`[NonDet α]` for each parameter, to build element holes. -/

/--
info: List.L.instNonDet {α : Type} : NonDet (List.L α)
-/
#guard_msgs in
#check List.L.instNonDet

/--
info: @List.L.narrow : {α : Type} → [NonDet α] → {β : Type} → [NonDet β] → ID → (List.L α → β) → β
-/
#guard_msgs in
#check @List.L.narrow

-- The nested type: its `List` field becomes `List.L Tree.L`.
/--
info: inductive X3.Tree.L : Type
number of parameters: 0
constructors:
X3.Tree.L.node : N.L → List.L Tree.L → Tree.L
X3.Tree.L.choice : ID → List Nat → (Nat → Tree.L) → Tree.L
X3.Tree.L.fail : Tree.L
X3.Tree.L.hole : ID → Tree.L
X3.Tree.L.guard : ID → Constraint → Tree.L → Tree.L
X3.Tree.L.cut : Tree.L
-/
#guard_msgs in
#print Tree.L

/-! ## `narrow`: arities, and argument holes owned by the variable (D2, D11) -/

section
variable (i : ID)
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

example : (N.L.narrow i (id : N.L → N.L)).branch 1 = .succ (.hole (i.child 0)) := rfl
example : (List.L.narrow i (id : List.L Bool.L → List.L Bool.L)).branch 1 =
    .cons (.hole (i.child 0)) (.hole (i.child 1)) := rfl
example : (Tree.L.narrow i (id : Tree.L → Tree.L)).branch 0 =
    .node (.hole (i.child 0)) (.hole (i.child 1)) := rfl
-- An index past the arities fails.
example : (N.L.narrow i (id : N.L → N.L)).branch 2 = .fail := rfl
end

/-! ## `embed` on ground values -/

example : List.L.embed Bool.L.embed [true, false] = .cons .true (.cons .false .nil) := rfl
example : Tree.L.embed (.node .zero [.node (.succ .zero) []]) =
    .node .zero (.cons (.node (.succ .zero) .nil) .nil) := rfl
example : Ev.L.embed (.succ (.succ .zero)) = .succ (.succ .zero) := rfl
example : Pt.L.embed ⟨.zero, .succ .zero⟩ = .mk .zero (.succ .zero) := rfl
example : Prod.L.embed N.L.embed Bool.L.embed (.zero, true) = .mk .zero .true := rfl

/-! ## Q5: `SizeOf` and nested lifted types

The lifted `Tree.L`, nested through `List.L`, gets its `SizeOf` instance and theorems from the
stock `inductive` command: nothing had to be turned off. What fails is the earlier binary node
`choice (l r : Unit → T)` in the *container* type: Lean then cannot prove the `SizeOf`
specification theorem of the nested type. A `Nat → T` field does not trigger it (tested in both
positions); the n-ary node therefore removes the problem. -/

/-- info: X3.Tree.L._sizeOf_1 (t : Tree.L) : Nat -/
#guard_msgs in
#check Tree.L._sizeOf_1

namespace OldShape
inductive LA (α : Type) where
  | nil
  | cons (h : α) (t : LA α)
  | choice (l : Unit → LA α)

/--
error: failed to generate `SizeOf` instance for `TA`:
  failed to generate sizeOf theorem for X3.OldShape.TA.node, (use `set_option genSizeOfSpec false` to disable theorem generation)
-/
#guard_msgs in
inductive TA where
  | node (k : LA TA)

inductive LB (α : Type) where
  | nil
  | cons (h : α) (t : LB α)
  | choice (l : Nat → LB α)

inductive TB where
  | node (k : LB TB)
  | choice (l r : Unit → TB)
end OldShape

/-! ## Rejected inputs -/

inductive Fn where
  | mk (f : N → Fn)

inductive Clash where
  | fail

inductive Vec : N → Type where
  | nil : Vec .zero

inductive HasNat where
  | mk (n : Nat)

end X3

/-- error: logic: function-typed fields are not supported: ∀ (a : X3.N), X3.Fn -/
#guard_msgs in
attribute [logic] X3.Fn

/-- error: logic: constructor X3.Clash.fail clashes with an extra constructor of the lifted type -/
#guard_msgs in
attribute [logic] X3.Clash

/-- error: logic: indexed families are not supported here (D26) -/
#guard_msgs in
attribute [logic] X3.Vec

/-- error: logic: type `Nat` has no lifted type yet (use `attribute [logic] Nat`) -/
#guard_msgs in
attribute [logic] X3.HasNat
