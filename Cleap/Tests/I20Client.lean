module

public import KicsLean.Core

/-!
# Cleap.Tests.I20Client: a client of the lifted types (step I20, T1)

doc/TASK-I20.md N6, T1. `KicsLean.Core` is a Lean module, and so is this file, which imports it without `import all`.
It writes a program over the lifted numbers and proves things of it by the laws. Then it asks for what is hidden, and
each pinned message says that this is the reason of the failure.

Of the three questions of N6 this file answers the first: can a client unfold it? `scripts/module_chain.py` answers
the second, whether an edit of a hidden body changes the public file, and `Cleap.Tests.I20Run` the third.
-/

namespace Cleap.Tests.I20Client

open KicsLean

/-! ## By the laws -/

/-- What the lift generates for a `match` with a recursive call: structural, and narrowing at a hole. The data types are
public by nature, so nothing is asked of `Core` but its constructors and `narrow`. Exposed, since the proof below
unfolds it. -/
@[expose] public def half : N.L → N.L
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ n) => .succ (half n)
  | .succ (.hole i) => N.L.narrow i fun _ => .cut
  | _ => .fail

theorem half_two : half (N.L.ofNat 2) = N.L.ofNat 1 := by
  simp only [N.L.ofNat_succ, N.L.ofNat_zero, half]

theorem half_two_value : (half (N.L.ofNat 2)).toNat? = some 1 := N.L.toNat?_eq_some_iff.mpr half_two

/-- A decision of the second constructor continues with a successor, whatever the function of the branches is. -/
theorem second_branch {β : Type} [NonDet β] (i : ID) (k : N.L → β) :
    ∃ alts, N.L.narrow i k = NonDet.choice i [0, 1] alts ∧ alts 1 = k (.succ (.hole (.arg 0 i))) :=
  let ⟨alts, h, _, h₁, _⟩ := N.L.narrow_branches i k
  ⟨alts, h, ID.child_eq 0 i ▸ h₁⟩

/-- The two halves of a supply name different variables. -/
theorem halves (s : Supply) : (free s.split.1 : N.L) ≠ free s.split.2 := by
  simp only [free_eq, Supply.split_eq, Supply.id_eq]
  intro h
  cases h

/-- The instances' bodies are exposed: the class's constructor and the type's own are the same to this file's types. -/
theorem same_choice (i : ID) (ars : List Nat) (alts : Nat → N.L) :
    NonDet.choice i ars alts = N.L.choice i ars alts := rfl

/-! ## What is hidden -/

/--
error: Type mismatch
  rfl
has type
  ?m.5 = ?m.5
but is expected to have type
  ID.child t i = ID.arg t i

Note: The following definitions were not unfolded because their definition is not exposed:
  ID.child ↦ 3
-/
#guard_msgs in
example (t : Nat) (i : ID) : i.child t = .arg t i := rfl

/--
error: Tactic `unfold` failed to unfold `Bool.L.narrow` in
  Bool.L.narrow i k =
    NonDet.choice i [0, 0] fun x =>
      match x with
      | 0 => k Bool.L.false
      | 1 => k Bool.L.true
      | x => NonDet.fail
-/
#guard_msgs in
example {β : Type} [NonDet β] (i : ID) (k : Bool.L → β) :
    Bool.L.narrow i k = NonDet.choice i [0, 0] fun | 0 => k .false | 1 => k .true | _ => NonDet.fail := by
  unfold Bool.L.narrow; rfl

/--
error: Invalid simp theorem `Supply.id`: Expected a definition with an exposed body
---
error: `simp` made no progress
-/
#guard_msgs in
example (s : Supply) : s.id = .prog s := by simp only [Supply.id]

-- The comparison of two IDs doesn't run here: a proof by decision belongs to a file that sees the bodies.
/--
error: Tactic `decide` failed to reduce
  @decide ((ID.prog [0] == ID.prog [1]) = false) (instDecidableEqBool (ID.prog [0] == ID.prog [1]) false)
to `true` or `false`.

After unfolding the instances `instDecidableEqBool` and `Bool.decEq`, reduction got stuck at
  (ID.prog [0]).beq (ID.prog [1])
-/
#guard_msgs in
example : (ID.prog [0] == ID.prog [1]) = false := by decide

-- A private helper of the converted file, and the printers that it imports for itself.
/-- error: Unknown constant `KicsLean.ID.eq_of_pathBeq` -/
#guard_msgs in
example := @ID.eq_of_pathBeq

/-- error: Unknown identifier `Printing.join_eq` -/
#guard_msgs in
example := @Printing.join_eq

end Cleap.Tests.I20Client
