module

-- The proofs below compare our printers with core's, whose bodies core hides (step I20). Nothing else needs them.
import all Init.Data.Format.Basic
-- As above: core's printers of a list and a pair.
import all Init.Data.Repr
-- As above: core's printer of an integer.
import all Init.Data.Int.Repr
public theorem CleapLibraryModule.KicsLean.Printing.runtime : True := trivial
/-!
# KicsLean.Printing: core's printing of lists, pairs and integers, without axioms (step I17)

The runtime's modules are free of axioms, their printers included (rule R8 of `lake exe audit`, `doc/DESIGN.md` L13).
In Lean 4.36.0 core's `Format.joinSep`, and so its printer of a list or a pair, has `propext`, by way of
the bit test in core's new compiled matches; and `Int.repr` has it by way of `String.append`. Here the three
are given again. Each is **proved equal to core's**, so nothing prints otherwise.

They are definitions and not instances: `KicsLean.Core` makes them local instances for the printers it
derives, and no file that imports it finds them.

**What this module promises** (step I20): the equalities with core's printers, and no body.
-/

public section

namespace KicsLean.Printing

open Std (Format ToFormat)

/-- The items with `sep` between them, as `Format.joinSep`. -/
def join (sep : Format) : List Format → Format
  | [] => .nil
  | x :: xs => xs.foldl (fun r y => r ++ sep ++ y) x

/-- What stands between two items. -/
def comma : Format := "," ++ Format.line

/-- A list of values that print as one word. -/
@[instance_reducible]
def reprAtoms {α : Type} [Repr α] [ReprAtom α] : Repr (List α) where
  reprPrec
    | [], _ => "[]"
    | x :: xs, _ => Format.bracketFill "[" (join comma ((x :: xs).map repr)) "]"

/-- A list of other values. -/
@[instance_reducible]
def reprList {α : Type} [Repr α] : Repr (List α) where
  reprPrec
    | [], _ => "[]"
    | x :: xs, _ => Format.bracket "[" (join comma ((x :: xs).map repr)) "]"

/-- A pair whose second component isn't a pair. -/
@[instance_reducible]
def reprPair {α β : Type} [Repr α] [Repr β] : Repr (α × β) where
  reprPrec p _ := Format.bracket "(" (join comma [repr p.1, repr p.2]) ")"

/-- An integer. -/
@[instance_reducible]
def reprInt : Repr Int where
  reprPrec
    | .ofNat n, _ => Nat.repr n
    | .negSucc n, prec => Repr.addAppParen (String.ofList ('-' :: Nat.toDigits 10 (n + 1))) prec

/-! ## Equal to core's -/

theorem join_eq {α : Type} [Repr α] (sep : Format) (xs : List α) :
    join sep (xs.map repr) = @Format.joinSep α ⟨repr⟩ xs sep := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys => exact List.foldl_map (f := repr) (g := fun r z => r ++ sep ++ z) (l := y :: ys) (init := repr x)

theorem reprAtoms_eq {α : Type} [Repr α] [ReprAtom α] : (reprAtoms : Repr (List α)) = (inferInstance : Repr (List α)) := by
  refine congrArg Repr.mk (funext fun xs => funext fun n => ?_)
  match xs with
  | [] => rfl
  | x :: xs => exact congrArg (fun f => Format.bracketFill "[" f "]") (join_eq comma (x :: xs))

theorem reprList_eq {α : Type} [Repr α] : (reprList : Repr (List α)) = instReprList := by
  refine congrArg Repr.mk (funext fun xs => funext fun n => ?_)
  match xs with
  | [] => rfl
  | x :: xs => exact congrArg (fun f => Format.bracket "[" f "]") (join_eq comma (x :: xs))

theorem reprPair_eq {α β : Type} [Repr α] [Repr β] :
    (reprPair : Repr (α × β)) = (inferInstance : Repr (α × β)) := by rfl

theorem reprInt_eq : reprInt = Int.instRepr := by
  refine congrArg Repr.mk (funext fun i => funext fun n => ?_)
  match i with
  | .ofNat _ => rfl
  | .negSucc m =>
    exact (congrArg (fun s : String => Repr.addAppParen s n)
      (String.ofList_append (l₁ := ['-']) (l₂ := Nat.toDigits 10 (m + 1)))).trans (ite_eq_left (Int.negSucc_lt_zero m)).symm

end KicsLean.Printing
