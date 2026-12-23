import Lean

/-!
The probes of step I17C, part 1. `probes-VERSION.txt` is what each version prints for this file:

    lean probes.lean > probes-VERSION.txt

First the signatures and axioms of the recursion, then those of the other primitives that differ, then which
inductive types eliminate into data.
-/

open Lean

set_option pp.universes true
#eval Lean.versionString
#eval Lean.githash
#print Acc
#print WellFounded
#check @Acc.rec
#check @Acc.casesOn
#check @WellFounded.fix
#check @WellFounded.fixF
#check @WellFounded.fixF_eq
#check @WellFounded.fix_eq
#print axioms WellFounded.fix
#print axioms WellFounded.fixF
#print axioms WellFounded.fixF_eq
#print axioms WellFounded.fix_eq
#print axioms Nat.strongRecOn
#print axioms Nat.div_le_self
theorem t (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
#print axioms t
theorem t2 (a : Nat) (h : a % 2 = 1) : a ≠ 0 := by omega
#print axioms t2
theorem u (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
#print axioms u
#print PSigma
#check @PSigma.rec
#check @Quot
#check @Quot.mk
#check @Quot.lift
#check @Quot.ind
#check @Quot.rec
#print axioms Quot.rec
#check @Quot.sound
#check @propext
#check @Classical.choice
#check @Nonempty.rec
#check @PProd
#check @PUnit.rec
#check @Subtype.rec
#check @Subtype
#check @Squash
#check @PSum.rec
#check @ULift.rec
#check @PLift
#check @False.rec
#check @Exists.rec
#check @funext
inductive MyAcc {α : Sort u} (r : α → α → Prop) : α → Prop
  | intro (x : α) (h : (y : α) → r y x → MyAcc r y) : MyAcc r x
inductive Chain : Nat → Prop
  | succ (n : Nat) : Chain n → Chain (n+1)
inductive Par (α : Type) : Prop
  | mk (h : α → Par α) : Par α
inductive NonRec (a b : Nat) : Prop
  | mk (h : a = b) : NonRec a b
inductive Idx : Nat → Nat → Prop
  | mk (a : Nat) : Idx a a
structure AndL (p q : Prop) : Prop where
  a : p
  b : q
inductive Nest : Nat → Prop
  | mk (n : Nat) (h : Nest n ∧ True) : Nest n
inductive AccT {α : Sort u} (r : α → α → Prop) : α → Type u
  | intro (x : α) (h : (y : α) → r y x → AccT r y) : AccT r x

run_meta
  for n in [`Acc, `MyAcc, `Chain, `Par, `NonRec, `Idx, `AndL, `Nest, `AccT, `Eq, `And, `False, `WellFounded] do
    let some (.recInfo r) := (← getEnv).find? (.str n "rec") | throwError "no rec {n}"
    let .inductInfo i ← getConstInfo n | unreachable!
    IO.println s!"{n} intoData={decide (r.levelParams.length > i.levelParams.length)} k={r.k} isRec={i.isRec}"
