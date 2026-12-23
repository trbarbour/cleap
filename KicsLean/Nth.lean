module

public theorem CleapLibraryModule.KicsLean.Nth.runtime : True := trivial
/-!
# KicsLean.Nth: the element at a position, without axioms (step I17, U2)

`doc/DESIGN.md` L13 wants the computations of generated programs to use no axiom. Core's `l[i]?` does so on
Lean 4.25.0, but on 4.36.0 it is compiled by way of a lemma about bits (`Nat.hasNotBit`) and uses `propext`,
and with it every definition, every inductive type and every class that names it. So what a program computes,
and what its scoping, typing and legality say, look a position up with `nth`, which is structural.

A proof is free to use core's lemmas: `nth_eq` and `nthD_eq` go from here to `l[i]?` and `List.getD`.
-/

public section

namespace KicsLean

/-- The element of a list at a position, from 0; `none` beyond the end. -/
@[expose] def nth {α : Type _} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => nth l n

/-- **`nth` is core's `l[n]?`.** -/
theorem nth_eq {α : Type _} : ∀ (l : List α) (n : Nat), nth l n = l[n]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => nth_eq l n

@[simp] theorem nth_nil {α : Type _} (n : Nat) : nth ([] : List α) n = none := rfl
@[simp] theorem nth_cons_zero {α : Type _} (a : α) (l : List α) : nth (a :: l) 0 = some a := rfl
@[simp] theorem nth_cons_succ {α : Type _} (a : α) (l : List α) (n : Nat) :
    nth (a :: l) (n + 1) = nth l n := rfl

/-- What is at a position is in the list. -/
theorem mem_of_nth {α : Type _} {l : List α} {n : Nat} {a : α} (h : nth l n = some a) : a ∈ l :=
  List.mem_of_getElem? (nth_eq l n ▸ h)

/-- The element at a position, or `d` beyond the end. -/
@[expose] def nthD {α : Type _} (l : List α) (n : Nat) (d : α) : α := (nth l n).getD d

/-- **`nthD` is core's `List.getD`.** -/
theorem nthD_eq {α : Type _} (l : List α) (n : Nat) (d : α) : nthD l n d = l.getD n d := by
  show (nth l n).getD d = (l[n]?).getD d
  rw [nth_eq]

@[simp] theorem nthD_nil {α : Type _} (n : Nat) (d : α) : nthD [] n d = d := rfl
@[simp] theorem nthD_cons_zero {α : Type _} (a : α) (l : List α) (d : α) : nthD (a :: l) 0 d = a := rfl
@[simp] theorem nthD_cons_succ {α : Type _} (a : α) (l : List α) (n : Nat) (d : α) :
    nthD (a :: l) (n + 1) d = nthD l n d := rfl

end KicsLean
