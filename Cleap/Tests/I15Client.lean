module

public import KicsLean.Solver

/-!
# Cleap.Tests.I15Client: what a client of a converted module sees (step I15.3, T4)

doc/TASK-I15.md N7, T4. `KicsLean.Linear` and `KicsLean.Solver` are Lean modules, and so is this file, which
imports them without `import all`. It uses the promised laws. Then it asks for what is hidden, once by each
way a proof could, and the pinned message says that this is the reason of the failure.

A checker's result can't be computed by the kernel here (`decide` would unfold it), so a certificate is taken
as a hypothesis. A test of particular certificates is a legacy file (`Cleap/Tests/Solver.lean`).
-/

namespace Cleap.Tests.I15Client

open KicsLean.Linear

/-! ## The promised laws -/

/-- An accepted derivation, read through the exposed meaning of the atom. -/
theorem derived (Γ : List Atom) (c : Comb) (h : checkDerive Γ (.le ⟨[-1], 1⟩) c = true) (ρ : Nat → Int)
    (hΓ : Models ρ Γ) : 1 ≤ ρ 0 := by
  have := checkDerive_sound h hΓ
  simp only [Atom.holds, Lin.eval, dot] at this
  omega

/-- The arithmetic of expressions, by its laws alone. -/
theorem arithmetic (p q : Lin) (ρ : Nat → Int) : ((p.sub q).add q).eval ρ = p.eval ρ := by
  simp only [Lin.eval_add, Lin.eval_sub]
  omega

/-- The driver runs by its equations, which are promised. -/
theorem no_budget (s : List Atom → Verdict) (Γ : List Atom) : solve s 0 Γ = [.unresolved Γ] := rfl

theorem closed (s : List Atom → Verdict) (f : Nat) (Γ : List Atom) (h : (solve s f Γ).all Leaf.isClosed = true)
    (ρ : Nat → Int) : ¬ Models ρ Γ := solve_all_closed s h ρ

theorem projected (y : Nat) (Γ Γ' : List Atom) (h : project y Γ = some Γ') (ρ : Nat → Int) (hρ : Models ρ Γ') :
    ∃ v, Models (update ρ y v) Γ := (project_iff h ρ).mpr hρ

/-! ## What is hidden -/

/--
error: Type mismatch
  rfl
has type
  ?m.7 = ?m.7
but is expected to have type
  (p.add q).const = p.const + q.const

Note: The following definitions were not unfolded because their definition is not exposed:
  Lin.add ↦ 11
-/
#guard_msgs in
example (p q : Lin) : (p.add q).const = p.const + q.const := rfl

/--
error: Invalid simp theorem `Lin.add`: Expected a definition with an exposed body
---
error: `simp` made no progress
-/
#guard_msgs in
example (p q : Lin) : (p.add q).const = p.const + q.const := by simp only [Lin.add]

/--
error: Tactic `unfold` failed to unfold `Lin.add` in
  (p.add q).const = p.const + q.const
-/
#guard_msgs in
example (p q : Lin) : (p.add q).const = p.const + q.const := by unfold Lin.add; rfl

/--
error: Tactic `decide` failed for proposition
  checkClose [Atom.le { coeffs := [], const := 1 }] [(0, 1)] = true
because its `Decidable` instance
  instDecidableEqBool (checkClose [Atom.le { coeffs := [], const := 1 }] [(0, 1)]) true
did not reduce to `isTrue` or `isFalse`.

After unfolding the instances `instDecidableEqBool` and `Bool.decEq`, reduction got stuck at the `Decidable` instance
  match checkClose [Atom.le { coeffs := [], const := 1 }] [(0, 1)], true with
  | false, false => isTrue ⋯
  | false, true => isFalse ⋯
  | true, false => isFalse ⋯
  | true, true => isTrue ⋯
-/
#guard_msgs in
example : checkClose [.le ⟨[], 1⟩] [(0, 1)] = true := by decide

-- A private helper has no name here: neither the pivot's search nor the lemma that states a hidden body.
/-- error: Unknown identifier `pick` -/
#guard_msgs in
example := @pick

/-- error: Unknown constant `KicsLean.Linear.Lin.add_def` -/
#guard_msgs in
example := @Lin.add_def

end Cleap.Tests.I15Client
